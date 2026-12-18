// Emits reflexivity, symmetry, identity, weakening, and transitivity theorems for
// `BinPos` and `BinInt` comparisons (`BinaryOrderLaws`).

use super::*;

/// Emit checked order and equality theorems for `BinPos` and `BinInt` with zero assumptions.
pub(in crate::arithmetic) fn emit_binary_order_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    ops: BinaryOps,
) -> Option<BinaryOrderLaws> {
    let BinaryOps {
        cmp3,
        cmp_lt,
        cmp_eq,
        cmp_gt,
        cmp3_rec,
        bin_pos,
        pos_one,
        pos_x0,
        pos_x1,
        pos_rec,
        bin_int,
        bin_zero,
        bin_pos_ctor,
        bin_neg_ctor,
        bin_int_rec,
        cmp3_flip,
        cmp3_is_lt,
        cmp3_is_eq,
        pos_cmp_acc,
        pos_eq,
        pos_lt,
        pos_le,
        bin_eq,
        bin_lt,
        bin_le,
        ..
    } = ops;

    // 1. cmp3_is_eq_true : Π(x : Cmp3). Id Two (cmp3_is_eq x) One -> Id Cmp3 x CEq
    let cmp3_is_eq_true = push_def(
        arena,
        declarations,
        |b| {
            let c = b.c0(cmp3);
            b.pi("x", c, |b| {
                let x = b.var("x");
                b.arrow(
                    b.id(b.two(), b.app1(cmp3_is_eq, x), b.two_one()),
                    b.id(c, x, b.c0(cmp_eq)),
                )
            })
        },
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("x_", c, |b| {
                    let x_ = b.var("x_");
                    b.arrow(
                        b.id(b.two(), b.app1(cmp3_is_eq, x_), b.two_one()),
                        b.id(c, x_, b.c0(cmp_eq)),
                    )
                });
                let blt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), b.var("h"))
                });
                let beq = b.lam("_h", b.id(b.two(), b.two_one(), b.two_one()), |b| {
                    b.refl(c, b.c0(cmp_eq))
                });
                let bgt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_gt), b.c0(cmp_eq)), b.var("h"))
                });
                b.apps(rec, &[m, blt, beq, bgt, b.var("x")])
            })
        },
    )?;

    // 2. cmp3_is_lt_true : Π(x : Cmp3). Id Two (cmp3_is_lt x) One -> Id Cmp3 x CLt
    let cmp3_is_lt_true = push_def(
        arena,
        declarations,
        |b| {
            let c = b.c0(cmp3);
            b.pi("x", c, |b| {
                let x = b.var("x");
                b.arrow(
                    b.id(b.two(), b.app1(cmp3_is_lt, x), b.two_one()),
                    b.id(c, x, b.c0(cmp_lt)),
                )
            })
        },
        |b| {
            let c = b.c0(cmp3);
            let rec = b.c_level(cmp3_rec, 0);
            b.lam("x", c, |b| {
                let m = b.lam("x_", c, |b| {
                    let x_ = b.var("x_");
                    b.arrow(
                        b.id(b.two(), b.app1(cmp3_is_lt, x_), b.two_one()),
                        b.id(c, x_, b.c0(cmp_lt)),
                    )
                });
                let blt = b.lam("_h", b.id(b.two(), b.two_one(), b.two_one()), |b| {
                    b.refl(c, b.c0(cmp_lt))
                });
                let beq = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)), b.var("h"))
                });
                let bgt = b.lam("h", b.id(b.two(), b.two_zero(), b.two_one()), |b| {
                    two_disc(b, false, b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), b.var("h"))
                });
                b.apps(rec, &[m, blt, beq, bgt, b.var("x")])
            })
        },
    )?;

    // 3. pos_cmp_acc_refl : Π(a : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a a acc) acc
    let pos_cmp_acc_refl = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("acc", c, |b| {
                    let a = b.var("a");
                    let acc = b.var("acc");
                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            b.lam("a", p, |b| {
                let m = b.lam("a_", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a_, a_, acc]), acc)
                    })
                });
                let c1 = b.lam("acc", c, |b| b.refl(c, b.var("acc")));
                let c0 = b.lam("a'", p, |b| {
                    let ih_ty = b.pi("acc", c, |b| {
                        let a = b.var("a'");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                    });
                    b.lam("ih", ih_ty, |b| b.var("ih"))
                });
                let cx1 = b.lam("a'", p, |b| {
                    let ih_ty = b.pi("acc", c, |b| {
                        let a = b.var("a'");
                        let acc = b.var("acc");
                        b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, a, acc]), acc)
                    });
                    b.lam("ih", ih_ty, |b| b.var("ih"))
                });
                b.apps(rec, &[m, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 4. pos_cmp_acc_eq_spec :
    //    Π(a b : BinPos) (acc : Cmp3). Id Cmp3 (pos_cmp_acc a b acc) CEq -> Σ(_ : Id BinPos a b). Id Cmp3 acc CEq
    let pos_cmp_acc_eq_spec = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]), b.c0(cmp_eq));
                        let res = b.sigma("_e", b.id(p, a, bv), |b| {
                            b.id(c, b.var("acc"), b.c0(cmp_eq))
                        });
                        b.arrow(h, res)
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let goal_of = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, acc: TermHandle| {
                b.sigma("_e", b.id(p, a, bv), |b| {
                    b.id(c, b.shift(acc, 0, 1), b.c0(cmp_eq))
                })
            };
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a_, bv, acc]), b.c0(cmp_eq));
                        b.arrow(h, goal_of(b, a_, bv, acc))
                    })
                })
            });
            // a = POne
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("acc", c, |b| {
                        let b_ = b.var("b_");
                        let acc = b.var("acc");
                        let h = b.id(
                            c,
                            b.apps(b.c0(pos_cmp_acc), &[b.c0(pos_one), b_, acc]),
                            b.c0(cmp_eq),
                        );
                        b.arrow(h, goal_of(b, b.c0(pos_one), b_, acc))
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| {
                        b.lam("acc", c, |b| {
                            let acc = b.var("acc");
                            b.lam("h", b.id(c, acc, b.c0(cmp_eq)), |b| {
                                let acc = b.var("acc");
                                b.ascribe(
                                    goal_of(b, b.c0(pos_one), b.c0(pos_one), acc),
                                    b.pair(b.refl(p, b.c0(pos_one)), b.var("h")),
                                )
                            })
                        })
                    },
                    |b, b0| {
                        b.lam("acc", c, |b| {
                            b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), |b| {
                                let b0_ = b.shift(b0, 0, 2);
                                let g =
                                    goal_of(b, b.c0(pos_one), b.app1(pos_x0, b0_), b.var("acc"));
                                cmp3_disc(b, ops, 0, 1, g, b.var("h"))
                            })
                        })
                    },
                    |b, b1| {
                        b.lam("acc", c, |b| {
                            b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_eq)), |b| {
                                let b1_ = b.shift(b1, 0, 2);
                                let g =
                                    goal_of(b, b.c0(pos_one), b.app1(pos_x1, b1_), b.var("acc"));
                                cmp3_disc(b, ops, 0, 1, g, b.var("h"))
                            })
                        })
                    },
                )
            });
            // Helper for a = PX0 a' (bit=false) and a = PX1 a' (bit=true)
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("acc", c, |b| {
                            let a = b.var("a'");
                            let bv = b.var("b");
                            let acc = b.var("acc");
                            let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]), b.c0(cmp_eq));
                            b.arrow(h, goal_of(b, a, bv, acc))
                        })
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("acc", c, |b| {
                                    let xa = b.app1(ctor_a, b.var("a'"));
                                    let b_ = b.var("b_");
                                    let acc = b.var("acc");
                                    let h = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[xa, b_, acc]),
                                        b.c0(cmp_eq),
                                    );
                                    b.arrow(h, goal_of(b, xa, b_, acc))
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => cmp = CGt != CEq
                                |b| {
                                    b.lam("acc", c, |b| {
                                        b.lam("h", b.id(c, b.c0(cmp_gt), b.c0(cmp_eq)), |b| {
                                            let xa = b.app1(ctor_a, b.var("a'"));
                                            let g = goal_of(b, xa, b.c0(pos_one), b.var("acc"));
                                            cmp3_disc(b, ops, 2, 1, g, b.var("h"))
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |b, b0| {
                                    b.lam("acc", c, |b| {
                                        let a = b.var("a'");
                                        let b0_ = b.shift(b0, 0, 1);
                                        let acc = b.var("acc");
                                        let rec_acc = if bit { b.c0(cmp_gt) } else { acc };
                                        let h_ty = b.id(
                                            c,
                                            b.apps(b.c0(pos_cmp_acc), &[a, b0_, rec_acc]),
                                            b.c0(cmp_eq),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let a = b.var("a'");
                                            let b0_ = b.shift(b0, 0, 2);
                                            let acc = b.var("acc");
                                            let rec_acc = if bit { b.c0(cmp_gt) } else { acc };
                                            let res =
                                                b.apps(b.var("ih"), &[b0_, rec_acc, b.var("h")]);
                                            let xa = b.app1(ctor_a, a);
                                            let xb = b.app1(pos_x0, b0_);
                                            let g = goal_of(b, xa, xb, acc);
                                            if bit {
                                                // snd res : Id Cmp3 CGt CEq -> absurd!
                                                cmp3_disc(b, ops, 2, 1, g, b.snd(res))
                                            } else {
                                                let eq_ab = b.fst(res);
                                                let f =
                                                    b.lam("_z", p, |b| b.app1(pos_x0, b.var("_z")));
                                                let eq_x = b.cong(p, p, f, a, b0_, eq_ab);
                                                b.ascribe(g, b.pair(eq_x, b.snd(res)))
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |b, b1| {
                                    b.lam("acc", c, |b| {
                                        let a = b.var("a'");
                                        let b1_ = b.shift(b1, 0, 1);
                                        let acc = b.var("acc");
                                        let rec_acc = if bit { acc } else { b.c0(cmp_lt) };
                                        let h_ty = b.id(
                                            c,
                                            b.apps(b.c0(pos_cmp_acc), &[a, b1_, rec_acc]),
                                            b.c0(cmp_eq),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let a = b.var("a'");
                                            let b1_ = b.shift(b1, 0, 2);
                                            let acc = b.var("acc");
                                            let rec_acc = if bit { acc } else { b.c0(cmp_lt) };
                                            let res =
                                                b.apps(b.var("ih"), &[b1_, rec_acc, b.var("h")]);
                                            let xa = b.app1(ctor_a, a);
                                            let xb = b.app1(pos_x1, b1_);
                                            let g = goal_of(b, xa, xb, acc);
                                            if !bit {
                                                // snd res : Id Cmp3 CLt CEq -> absurd!
                                                cmp3_disc(b, ops, 0, 1, g, b.snd(res))
                                            } else {
                                                let eq_ab = b.fst(res);
                                                let f =
                                                    b.lam("_z", p, |b| b.app1(pos_x1, b.var("_z")));
                                                let eq_x = b.cong(p, p, f, a, b1_, eq_ab);
                                                b.ascribe(g, b.pair(eq_x, b.snd(res)))
                                            }
                                        })
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 5. pos_cmp_acc_flip :
    //    Π(a b : BinPos) (acc : Cmp3).
    //      Id Cmp3 (pos_cmp_acc b a (cmp3_flip acc)) (cmp3_flip (pos_cmp_acc a b acc))
    let pos_cmp_acc_flip = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.app1(cmp3_flip, acc)]);
                        let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]));
                        b.id(c, lhs, rhs)
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc", c, |b| {
                        let a_ = b.var("a_");
                        let bv = b.var("b");
                        let acc = b.var("acc");
                        let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a_, b.app1(cmp3_flip, acc)]);
                        let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a_, bv, acc]));
                        b.id(c, lhs, rhs)
                    })
                })
            });
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("acc", c, |b| {
                        let b_ = b.var("b_");
                        let acc = b.var("acc");
                        let lhs = b.apps(
                            b.c0(pos_cmp_acc),
                            &[b_, b.c0(pos_one), b.app1(cmp3_flip, acc)],
                        );
                        let rhs = b.app1(
                            cmp3_flip,
                            b.apps(b.c0(pos_cmp_acc), &[b.c0(pos_one), b_, acc]),
                        );
                        b.id(c, lhs, rhs)
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| b.lam("acc", c, |b| b.refl(c, b.app1(cmp3_flip, b.var("acc")))),
                    |b, _| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_gt))),
                    |b, _| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_gt))),
                )
            });
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("acc", c, |b| {
                            let a = b.var("a'");
                            let bv = b.var("b");
                            let acc = b.var("acc");
                            let lhs = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.app1(cmp3_flip, acc)]);
                            let rhs = b.app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[a, bv, acc]));
                            b.id(c, lhs, rhs)
                        })
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("acc", c, |b| {
                                    let xa = b.app1(ctor_a, b.var("a'"));
                                    let b_ = b.var("b_");
                                    let acc = b.var("acc");
                                    let lhs = b
                                        .apps(b.c0(pos_cmp_acc), &[b_, xa, b.app1(cmp3_flip, acc)]);
                                    let rhs = b
                                        .app1(cmp3_flip, b.apps(b.c0(pos_cmp_acc), &[xa, b_, acc]));
                                    b.id(c, lhs, rhs)
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                |b| b.lam("acc", c, |b| b.refl(c, b.c0(cmp_lt))),
                                |b, b0| {
                                    b.lam("acc", c, |b| {
                                        let b0_ = b.shift(b0, 0, 1);
                                        let rec_acc = if bit { b.c0(cmp_gt) } else { b.var("acc") };
                                        b.apps(b.var("ih"), &[b0_, rec_acc])
                                    })
                                },
                                |b, b1| {
                                    b.lam("acc", c, |b| {
                                        let b1_ = b.shift(b1, 0, 1);
                                        let rec_acc = if bit { b.var("acc") } else { b.c0(cmp_lt) };
                                        b.apps(b.var("ih"), &[b1_, rec_acc])
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // 6. pos_cmp_acc_acc_mono :
    //    Π(a b : BinPos) (acc1 acc2 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a b acc2) CLt
    //    Since `pos_cmp_acc a b acc` only returns `acc` when `a == b`, and otherwise ignores `acc`,
    //    this single lemma gives lt->le (`CEq -> CLt`), lt->gt_acc (`CEq -> CGt`), and gt_acc->lt (`CGt -> CEq`)!
    let pos_cmp_acc_mono = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("acc1", c, |b| {
                        b.pi("acc2", c, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let a1 = b.var("acc1");
                            let a2 = b.var("acc2");
                            let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                            let imp = b.arrow(b.id(c, a1, b.c0(cmp_lt)), b.id(c, a2, b.c0(cmp_lt)));
                            let concl =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a2]), b.c0(cmp_lt));
                            b.arrow(h, b.arrow(imp, concl))
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let body_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                b.pi("acc1", c, |b| {
                    b.pi("acc2", c, |b| {
                        let a = b.shift(a, 0, 2);
                        let bv = b.shift(bv, 0, 2);
                        let a1 = b.var("acc1");
                        let a2 = b.var("acc2");
                        let h = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                        let imp = b.arrow(b.id(c, a1, b.c0(cmp_lt)), b.id(c, a2, b.c0(cmp_lt)));
                        let concl = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a2]), b.c0(cmp_lt));
                        b.arrow(h, b.arrow(imp, concl))
                    })
                })
            };
            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| body_ty(b, b.var("a_"), b.var("b")))
            });
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| body_ty(b, b.c0(pos_one), b.var("b_")));
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    |b| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                let a1 = b.var("acc1");
                                b.lam("h", b.id(c, a1, b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("imp", imp, |b| b.apps(b.var("imp"), &[b.var("h")]))
                                })
                            })
                        })
                    },
                    |b, _| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("_imp", imp, |b| b.refl(c, b.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                    |b, _| {
                        b.lam("acc1", c, |b| {
                            b.lam("acc2", c, |b| {
                                b.lam("h", b.id(c, b.c0(cmp_lt), b.c0(cmp_lt)), |b| {
                                    let imp = b.arrow(
                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                    );
                                    b.lam("_imp", imp, |b| b.refl(c, b.c0(cmp_lt)))
                                })
                            })
                        })
                    },
                )
            });
            let step_branch = |b: &Builder<'_>, bit: bool| {
                let ctor_a = if bit { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| body_ty(b, b.var("a'"), b.var("b")));
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                body_ty(b, b.app1(ctor_a, b.var("a'")), b.var("b_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => h : Id Cmp3 CGt CLt
                                |b| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            b.lam("h", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                let imp = b.arrow(
                                                    b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                    b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                );
                                                b.lam("_imp", imp, |b| b.var("h"))
                                            })
                                        })
                                    })
                                },
                                // b = PX0 b'
                                |b, b0| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            let b0_ = b.shift(b0, 0, 2);
                                            if !bit {
                                                b.apps(
                                                    b.var("ih"),
                                                    &[b0_, b.var("acc1"), b.var("acc2")],
                                                )
                                            } else {
                                                let a = b.var("a'");
                                                let h_ty = b.id(
                                                    c,
                                                    b.apps(
                                                        b.c0(pos_cmp_acc),
                                                        &[a, b0_, b.c0(cmp_gt)],
                                                    ),
                                                    b.c0(cmp_lt),
                                                );
                                                b.lam("h", h_ty, |b| {
                                                    let imp = b.arrow(
                                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                    );
                                                    b.lam("_imp", imp, |b| b.var("h"))
                                                })
                                            }
                                        })
                                    })
                                },
                                // b = PX1 b'
                                |b, b1| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            let b1_ = b.shift(b1, 0, 2);
                                            if bit {
                                                b.apps(
                                                    b.var("ih"),
                                                    &[b1_, b.var("acc1"), b.var("acc2")],
                                                )
                                            } else {
                                                let a = b.var("a'");
                                                let h_ty = b.id(
                                                    c,
                                                    b.apps(
                                                        b.c0(pos_cmp_acc),
                                                        &[a, b1_, b.c0(cmp_lt)],
                                                    ),
                                                    b.c0(cmp_lt),
                                                );
                                                b.lam("h", h_ty, |b| {
                                                    let imp = b.arrow(
                                                        b.id(c, b.var("acc1"), b.c0(cmp_lt)),
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                    );
                                                    b.lam("_imp", imp, |b| b.var("h"))
                                                })
                                            }
                                        })
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_branch(b, false);
            let cx1 = step_branch(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // Helper closures for using `pos_cmp_acc_mono`:
    //   strict_to_any(a, b, acc2, h : pos_cmp_acc a b CEq = CLt) -> pos_cmp_acc a b acc2 = CLt
    //   gt_to_any(a, b, acc2, h : pos_cmp_acc a b CGt = CLt) -> pos_cmp_acc a b acc2 = CLt
    let lift_non_lt_acc = |b: &Builder<'_>,
                           a: TermHandle,
                           bv: TermHandle,
                           src_tag: u8, // 1=CEq, 2=CGt
                           dst: TermHandle,
                           h: TermHandle| {
        let c = b.c0(cmp3);
        let src = if src_tag == 1 {
            b.c0(cmp_eq)
        } else {
            b.c0(cmp_gt)
        };
        let imp = b.lam("_abs", b.id(c, src, b.c0(cmp_lt)), |b| {
            let dst1 = b.shift(dst, 0, 1);
            cmp3_disc(
                b,
                ops,
                src_tag,
                0,
                b.id(c, dst1, b.c0(cmp_lt)),
                b.var("_abs"),
            )
        });
        b.apps(b.c0(pos_cmp_acc_mono), &[a, bv, src, dst, h, imp])
    };

    // 7. pos_cmp_acc_trans :
    //    Π(a b c : BinPos) (acc1 acc2 acc3 : Cmp3).
    //      Id Cmp3 (pos_cmp_acc a b acc1) CLt ->
    //      Id Cmp3 (pos_cmp_acc b c acc2) CLt ->
    //      (Id Cmp3 acc1 CLt -> Id Cmp3 acc2 CLt -> Id Cmp3 acc3 CLt) ->
    //      Id Cmp3 (pos_cmp_acc a c acc3) CLt
    //    One single structural induction proves all four transitivity laws (<=&<=, <&<=, <=&<, <&<)!
    let pos_cmp_acc_trans = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("c", p, |b| {
                        b.pi("acc1", c, |b| {
                            b.pi("acc2", c, |b| {
                                b.pi("acc3", c, |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b");
                                    let cv = b.var("c");
                                    let a1 = b.var("acc1");
                                    let a2 = b.var("acc2");
                                    let a3 = b.var("acc3");
                                    let h1 = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]),
                                        b.c0(cmp_lt),
                                    );
                                    let h2 = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]),
                                        b.c0(cmp_lt),
                                    );
                                    let comb = b.arrow(
                                        b.id(c, a1, b.c0(cmp_lt)),
                                        b.arrow(
                                            b.id(c, a2, b.c0(cmp_lt)),
                                            b.id(c, a3, b.c0(cmp_lt)),
                                        ),
                                    );
                                    let concl = b.id(
                                        c,
                                        b.apps(b.c0(pos_cmp_acc), &[a, cv, a3]),
                                        b.c0(cmp_lt),
                                    );
                                    b.arrow(h1, b.arrow(h2, b.arrow(comb, concl)))
                                })
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let rec = b.c_level(pos_rec, 0);
            let tail_ty = |b: &Builder<'_>, a: TermHandle, bv: TermHandle, cv: TermHandle| {
                b.pi("acc1", c, |b| {
                    b.pi("acc2", c, |b| {
                        b.pi("acc3", c, |b| {
                            let a = b.shift(a, 0, 3);
                            let bv = b.shift(bv, 0, 3);
                            let cv = b.shift(cv, 0, 3);
                            let a1 = b.var("acc1");
                            let a2 = b.var("acc2");
                            let a3 = b.var("acc3");
                            let h1 = b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                            let h2 =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]), b.c0(cmp_lt));
                            let comb = b.arrow(
                                b.id(c, a1, b.c0(cmp_lt)),
                                b.arrow(b.id(c, a2, b.c0(cmp_lt)), b.id(c, a3, b.c0(cmp_lt))),
                            );
                            let concl =
                                b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, cv, a3]), b.c0(cmp_lt));
                            b.arrow(h1, b.arrow(h2, b.arrow(comb, concl)))
                        })
                    })
                })
            };
            let abs_lam =
                |b: &Builder<'_>, a: TermHandle, bv: TermHandle, cv: TermHandle, which: u8| {
                    // which=0: concl is CLt = CLt (refl); which=1: h1 is CGt = CLt; which=2: h2 is CGt = CLt
                    b.lam("acc1", c, |b| {
                        b.lam("acc2", c, |b| {
                            b.lam("acc3", c, |b| {
                                let a = b.shift(a, 0, 3);
                                let bv = b.shift(bv, 0, 3);
                                let cv = b.shift(cv, 0, 3);
                                let a1 = b.var("acc1");
                                let a2 = b.var("acc2");
                                let a3 = b.var("acc3");
                                let h1_ty =
                                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[a, bv, a1]), b.c0(cmp_lt));
                                let h2_ty =
                                    b.id(c, b.apps(b.c0(pos_cmp_acc), &[bv, cv, a2]), b.c0(cmp_lt));
                                let comb_ty = b.arrow(
                                    b.id(c, a1, b.c0(cmp_lt)),
                                    b.arrow(b.id(c, a2, b.c0(cmp_lt)), b.id(c, a3, b.c0(cmp_lt))),
                                );
                                b.lam("h1", h1_ty, |b| {
                                    b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                        b.lam("comb", b.shift(comb_ty, 0, 2), |b| {
                                            let a = b.shift(a, 0, 3);
                                            let cv = b.shift(cv, 0, 3);
                                            let g = b.id(
                                                c,
                                                b.apps(b.c0(pos_cmp_acc), &[a, cv, b.var("acc3")]),
                                                b.c0(cmp_lt),
                                            );
                                            match which {
                                                0 => b.refl(c, b.c0(cmp_lt)),
                                                1 => cmp3_disc(b, ops, 2, 0, g, b.var("h1")),
                                                _ => cmp3_disc(b, ops, 2, 0, g, b.var("h2")),
                                            }
                                        })
                                    })
                                })
                            })
                        })
                    })
                };

            let motive_a = b.lam("a_", p, |b| {
                b.pi("b", p, |b| {
                    b.pi("c", p, |b| tail_ty(b, b.var("a_"), b.var("b"), b.var("c")))
                })
            });

            // a = POne
            let c1 = b.lam("b", p, |b| {
                let mb = b.lam("b_", p, |b| {
                    b.pi("c", p, |b| {
                        tail_ty(b, b.c0(pos_one), b.var("b_"), b.var("c"))
                    })
                });
                pos_case(
                    b,
                    ops,
                    mb,
                    b.var("b"),
                    // a = POne, b = POne
                    |b| {
                        b.lam("c", p, |b| {
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.c0(pos_one), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                // c = POne: acc1 = CLt, acc2 = CLt -> comb h1 h2
                                |b| {
                                    b.lam("acc1", c, |b| {
                                        b.lam("acc2", c, |b| {
                                            b.lam("acc3", c, |b| {
                                                let a1 = b.var("acc1");
                                                let a2 = b.var("acc2");
                                                let a3 = b.var("acc3");
                                                let comb_ty = b.arrow(
                                                    b.id(c, a1, b.c0(cmp_lt)),
                                                    b.arrow(
                                                        b.id(c, a2, b.c0(cmp_lt)),
                                                        b.id(c, a3, b.c0(cmp_lt)),
                                                    ),
                                                );
                                                b.lam("h1", b.id(c, a1, b.c0(cmp_lt)), |b| {
                                                    b.lam(
                                                        "h2",
                                                        b.id(c, b.var("acc2"), b.c0(cmp_lt)),
                                                        |b| {
                                                            b.lam(
                                                                "comb",
                                                                b.shift(comb_ty, 0, 2),
                                                                |b| {
                                                                    b.apps(
                                                                        b.var("comb"),
                                                                        &[b.var("h1"), b.var("h2")],
                                                                    )
                                                                },
                                                            )
                                                        },
                                                    )
                                                })
                                            })
                                        })
                                    })
                                },
                                // c = PX0 c' => CLt = CLt
                                |b, c0| {
                                    abs_lam(b, b.c0(pos_one), b.c0(pos_one), b.app1(pos_x0, c0), 0)
                                },
                                // c = PX1 c' => CLt = CLt
                                |b, c1| {
                                    abs_lam(b, b.c0(pos_one), b.c0(pos_one), b.app1(pos_x1, c1), 0)
                                },
                            )
                        })
                    },
                    // a = POne, b = PX0 b'
                    |b, b0| {
                        b.lam("c", p, |b| {
                            let xb = b.app1(pos_x0, b.shift(b0, 0, 1));
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.shift(xb, 0, 1), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                |b| abs_lam(b, b.c0(pos_one), xb, b.c0(pos_one), 2),
                                |b, c0| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |b, c1| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                    // a = POne, b = PX1 b'
                    |b, b1| {
                        b.lam("c", p, |b| {
                            let xb = b.app1(pos_x1, b.shift(b1, 0, 1));
                            let mc = b.lam("c_", p, |b| {
                                tail_ty(b, b.c0(pos_one), b.shift(xb, 0, 1), b.var("c_"))
                            });
                            pos_case(
                                b,
                                ops,
                                mc,
                                b.var("c"),
                                |b| abs_lam(b, b.c0(pos_one), xb, b.c0(pos_one), 2),
                                |b, c0| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x0, c0),
                                        0,
                                    )
                                },
                                |b, c1| {
                                    abs_lam(
                                        b,
                                        b.c0(pos_one),
                                        b.shift(xb, 0, 2),
                                        b.app1(pos_x1, c1),
                                        0,
                                    )
                                },
                            )
                        })
                    },
                )
            });

            // Helper for a = PX(bit_a) a'
            let step_a = |b: &Builder<'_>, bit_a: bool| {
                let ctor_a = if bit_a { pos_x1 } else { pos_x0 };
                b.lam("a'", p, |b| {
                    let ih_ty = b.pi("b", p, |b| {
                        b.pi("c", p, |b| tail_ty(b, b.var("a'"), b.var("b"), b.var("c")))
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("b", p, |b| {
                            let mb = b.lam("b_", p, |b| {
                                b.pi("c", p, |b| {
                                    tail_ty(b, b.app1(ctor_a, b.var("a'")), b.var("b_"), b.var("c"))
                                })
                            });
                            pos_case(
                                b,
                                ops,
                                mb,
                                b.var("b"),
                                // b = POne => h1 : CGt = CLt
                                |b| {
                                    b.lam("c", p, |b| {
                                        abs_lam(
                                            b,
                                            b.app1(ctor_a, b.var("a'")),
                                            b.c0(pos_one),
                                            b.var("c"),
                                            1,
                                        )
                                    })
                                },
                                // b = PX0 b' (bit_b = false)
                                |b, b0| {
                                    let bit_b = false;
                                    let ctor_b = pos_x0;
                                    b.lam("c", p, |b| {
                                        let b0_ = b.shift(b0, 0, 1);
                                        let mc = b.lam("c_", p, |b| {
                                            tail_ty(
                                                b,
                                                b.app1(ctor_a, b.var("a'")),
                                                b.app1(ctor_b, b.shift(b0_, 0, 1)),
                                                b.var("c_"),
                                            )
                                        });
                                        let make_step_c = |b: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let ctor_c = if bit_c { pos_x1 } else { pos_x0 };
                                            let b0_c = b.shift(b0_, 0, 2);
                                            b.lam("acc1", c, |b| {
                                                b.lam("acc2", c, |b| {
                                                    b.lam("acc3", c, |b| {
                                                        let a = b.var("a'");
                                                        let bsub = b.shift(b0_c, 0, 3);
                                                        let csub = b.shift(csub, 0, 3);
                                                        let a1 = b.var("acc1");
                                                        let a2 = b.var("acc2");
                                                        let a3 = b.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[a, bsub, r1],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let h2_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let comb_ty = b.arrow(
                                                            b.id(c, a1, b.c0(cmp_lt)),
                                                            b.arrow(
                                                                b.id(c, a2, b.c0(cmp_lt)),
                                                                b.id(c, a3, b.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        b.lam("h1", h1_ty, |b| {
                                                            b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                                                b.lam(
                                                                    "comb",
                                                                    b.shift(comb_ty, 0, 2),
                                                                    |b| {
                                                                        let bsub = b.shift(bsub, 0, 3);
                                                                        let csub = b.shift(csub, 0, 3);
                                                                        let r1 = b.shift(r1, 0, 3);
                                                                        let r2 = b.shift(r2, 0, 3);
                                                                        let r3 = b.shift(r3, 0, 3);
                                                                        let _ = ctor_c;
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                b.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                // r3 = CLt!
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        b.refl(c, b.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                // r1 = CGt -> absurd!
                                                                                b.lam("p1", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                // r2 = CGt -> absurd!
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("p2", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        b.apps(
                                                                            b.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                b.var("h1"),
                                                                                b.var("h2"),
                                                                                inner_comb,
                                                                            ],
                                                                        )
                                                                    },
                                                                )
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        };
                                        pos_case(
                                            b,
                                            ops,
                                            mc,
                                            b.var("c"),
                                            |b| {
                                                abs_lam(
                                                    b,
                                                    b.app1(ctor_a, b.var("a'")),
                                                    b.app1(ctor_b, b0_),
                                                    b.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |b, c0| make_step_c(b, false, c0),
                                            |b, c1| make_step_c(b, true, c1),
                                        )
                                    })
                                },
                                // b = PX1 b' (bit_b = true)
                                |b, b1| {
                                    let bit_b = true;
                                    let ctor_b = pos_x1;
                                    b.lam("c", p, |b| {
                                        let b1_ = b.shift(b1, 0, 1);
                                        let mc = b.lam("c_", p, |b| {
                                            tail_ty(
                                                b,
                                                b.app1(ctor_a, b.var("a'")),
                                                b.app1(ctor_b, b.shift(b1_, 0, 1)),
                                                b.var("c_"),
                                            )
                                        });
                                        let make_step_c = |b: &Builder<'_>, bit_c: bool, csub: TermHandle| {
                                            let b1_c = b.shift(b1_, 0, 2);
                                            b.lam("acc1", c, |b| {
                                                b.lam("acc2", c, |b| {
                                                    b.lam("acc3", c, |b| {
                                                        let a = b.var("a'");
                                                        let bsub = b.shift(b1_c, 0, 3);
                                                        let csub = b.shift(csub, 0, 3);
                                                        let a1 = b.var("acc1");
                                                        let a2 = b.var("acc2");
                                                        let a3 = b.var("acc3");
                                                        let r1 = match (bit_a, bit_b) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a1,
                                                        };
                                                        let r2 = match (bit_b, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a2,
                                                        };
                                                        let r3 = match (bit_a, bit_c) {
                                                            (false, true) => b.c0(cmp_lt),
                                                            (true, false) => b.c0(cmp_gt),
                                                            _ => a3,
                                                        };
                                                        let h1_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[a, bsub, r1],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let h2_ty = b.id(
                                                            c,
                                                            b.apps(
                                                                b.c0(pos_cmp_acc),
                                                                &[bsub, csub, r2],
                                                            ),
                                                            b.c0(cmp_lt),
                                                        );
                                                        let comb_ty = b.arrow(
                                                            b.id(c, a1, b.c0(cmp_lt)),
                                                            b.arrow(
                                                                b.id(c, a2, b.c0(cmp_lt)),
                                                                b.id(c, a3, b.c0(cmp_lt)),
                                                            ),
                                                        );
                                                        b.lam("h1", h1_ty, |b| {
                                                            b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                                                                b.lam(
                                                                    "comb",
                                                                    b.shift(comb_ty, 0, 2),
                                                                    |b| {
                                                                        let bsub = b.shift(bsub, 0, 3);
                                                                        let csub = b.shift(csub, 0, 3);
                                                                        let r1 = b.shift(r1, 0, 3);
                                                                        let r2 = b.shift(r2, 0, 3);
                                                                        let r3 = b.shift(r3, 0, 3);
                                                                        let inner_comb = match (bit_a, bit_b, bit_c) {
                                                                            (false, false, false) | (true, true, true) => {
                                                                                b.var("comb")
                                                                            }
                                                                            (false, false, true) | (false, true, true) => {
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        b.refl(c, b.c0(cmp_lt))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (true, false, false) | (true, false, true) => {
                                                                                b.lam("p1", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                    b.lam("_p2", b.id(c, b.shift(r2, 0, 1), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p1"))
                                                                                    })
                                                                                })
                                                                            }
                                                                            (false, true, false) | (true, true, false) => {
                                                                                b.lam("_p1", b.id(c, r1, b.c0(cmp_lt)), |b| {
                                                                                    b.lam("p2", b.id(c, b.c0(cmp_gt), b.c0(cmp_lt)), |b| {
                                                                                        cmp3_disc(b, ops, 2, 0, b.id(c, b.shift(r3, 0, 2), b.c0(cmp_lt)), b.var("p2"))
                                                                                    })
                                                                                })
                                                                            }
                                                                        };
                                                                        b.apps(
                                                                            b.var("ih"),
                                                                            &[
                                                                                bsub,
                                                                                csub,
                                                                                r1,
                                                                                r2,
                                                                                r3,
                                                                                b.var("h1"),
                                                                                b.var("h2"),
                                                                                inner_comb,
                                                                            ],
                                                                        )
                                                                    },
                                                                )
                                                            })
                                                        })
                                                    })
                                                })
                                            })
                                        };
                                        pos_case(
                                            b,
                                            ops,
                                            mc,
                                            b.var("c"),
                                            |b| {
                                                abs_lam(
                                                    b,
                                                    b.app1(ctor_a, b.var("a'")),
                                                    b.app1(ctor_b, b1_),
                                                    b.c0(pos_one),
                                                    2,
                                                )
                                            },
                                            |b, c0| make_step_c(b, false, c0),
                                            |b, c1| make_step_c(b, true, c1),
                                        )
                                    })
                                },
                            )
                        })
                    })
                })
            };
            let c0 = step_a(b, false);
            let cx1 = step_a(b, true);
            b.lam("a", p, |b| {
                b.apps(rec, &[motive_a, c1, c0, cx1, b.var("a")])
            })
        },
    )?;

    // Helper: `pos_eq_sym : Π a b. Id Two (pos_eq a b) (pos_eq b a)`
    let pos_eq_sym = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    b.id(
                        b.two(),
                        b.app2(pos_eq, b.var("a"), b.var("b")),
                        b.app2(pos_eq, b.var("b"), b.var("a")),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            let rec = b.c_level(cmp3_rec, 0);
            // cmp3_is_eq (cmp3_flip x) = cmp3_is_eq x
            let is_eq_flip = |b: &Builder<'_>, x: TermHandle| {
                let m = b.lam("c_", c, |b| {
                    let c_ = b.var("c_");
                    b.id(
                        two,
                        b.app1(cmp3_is_eq, b.app1(cmp3_flip, c_)),
                        b.app1(cmp3_is_eq, c_),
                    )
                });
                b.apps(
                    rec,
                    &[
                        m,
                        b.refl(two, b.two_zero()),
                        b.refl(two, b.two_one()),
                        b.refl(two, b.two_zero()),
                        x,
                    ],
                )
            };
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    let ab = b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]);
                    let ba = b.apps(b.c0(pos_cmp_acc), &[bv, a, b.c0(cmp_eq)]);
                    // flip_eq : Id Cmp3 ba (cmp3_flip ab)
                    let flip_eq = b.apps(b.c0(pos_cmp_acc_flip), &[a, bv, b.c0(cmp_eq)]);
                    let f = b.lam("_x", c, |b| b.app1(cmp3_is_eq, b.var("_x")));
                    let step1 = b.cong(c, two, f, ba, b.app1(cmp3_flip, ab), flip_eq);
                    let step2 = is_eq_flip(b, ab);
                    let ba_eq_ab = b.trans(
                        two,
                        b.app1(cmp3_is_eq, ba),
                        b.app1(cmp3_is_eq, b.app1(cmp3_flip, ab)),
                        b.app1(cmp3_is_eq, ab),
                        step1,
                        step2,
                    );
                    b.sym(
                        two,
                        b.app1(cmp3_is_eq, ba),
                        b.app1(cmp3_is_eq, ab),
                        ba_eq_ab,
                    )
                })
            })
        },
    )?;

    // Helper: `pos_eq_true_to_id : Π a b. Id Two (pos_eq a b) One -> Id BinPos a b`
    let pos_eq_true_to_id = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        b.id(p, a, bv),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam(
                        "h",
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let ab = b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]);
                            let ab_eq = b.apps(b.c0(cmp3_is_eq_true), &[ab, b.var("h")]);
                            let pair =
                                b.apps(b.c0(pos_cmp_acc_eq_spec), &[a, bv, b.c0(cmp_eq), ab_eq]);
                            b.fst(pair)
                        },
                    )
                })
            })
        },
    )?;

    // Helper: `pos_eq_to_le`, `pos_lt_to_le`, and the 4 `pos_*_trans` lemmas
    let pos_eq_to_le = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_eq, a, bv), b.two_one()),
                        b.id(b.two(), b.app2(pos_le, a, bv), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam("h", b.id(two, b.app2(pos_eq, a, bv), b.two_one()), |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let eq_ab = b.apps(b.c0(pos_eq_true_to_id), &[a, bv, b.var("h")]);
                        let refl_le = b.apps(b.c0(pos_cmp_acc_refl), &[a, b.c0(cmp_lt)]);
                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                        let aa_le = b.cong(
                            c,
                            two,
                            f,
                            b.apps(b.c0(pos_cmp_acc), &[a, a, b.c0(cmp_lt)]),
                            b.c0(cmp_lt),
                            refl_le,
                        );
                        let pred = b.lam("w", p, |b| {
                            b.id(two, b.app2(pos_le, b.var("a"), b.var("w")), b.two_one())
                        });
                        b.transport(p, pred, a, bv, eq_ab, aa_le)
                    })
                })
            })
        },
    )?;

    let pos_lt_to_le = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin_pos);
            b.pi("a", p, |b| {
                b.pi("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.arrow(
                        b.id(b.two(), b.app2(pos_lt, a, bv), b.two_one()),
                        b.id(b.two(), b.app2(pos_le, a, bv), b.two_one()),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin_pos);
            let c = b.c0(cmp3);
            let two = b.two();
            b.lam("a", p, |b| {
                b.lam("b", p, |b| {
                    let a = b.var("a");
                    let bv = b.var("b");
                    b.lam("h", b.id(two, b.app2(pos_lt, a, bv), b.two_one()), |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let ab_lt = b.apps(
                            b.c0(cmp3_is_lt_true),
                            &[
                                b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_eq)]),
                                b.var("h"),
                            ],
                        );
                        let ab_le = lift_non_lt_acc(b, a, bv, 1, b.c0(cmp_lt), ab_lt);
                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                        b.cong(
                            c,
                            two,
                            f,
                            b.apps(b.c0(pos_cmp_acc), &[a, bv, b.c0(cmp_lt)]),
                            b.c0(cmp_lt),
                            ab_le,
                        )
                    })
                })
            })
        },
    )?;

    let emit_pos_trans = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          r1_strict: bool,
                          r2_strict: bool|
     -> Option<u32> {
        let r1 = if r1_strict { pos_lt } else { pos_le };
        let r2 = if r2_strict { pos_lt } else { pos_le };
        let r3_strict = r1_strict || r2_strict;
        let r3 = if r3_strict { pos_lt } else { pos_le };
        push_def(
            arena,
            declarations,
            |b| {
                let p = b.c0(bin_pos);
                let two = b.two();
                b.pi("a", p, |b| {
                    b.pi("b", p, |b| {
                        b.pi("c", p, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let cv = b.var("c");
                            b.arrow(
                                b.id(two, b.app2(r1, a, bv), b.two_one()),
                                b.arrow(
                                    b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                    b.id(two, b.app2(r3, a, cv), b.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |b| {
                let p = b.c0(bin_pos);
                let c = b.c0(cmp3);
                let two = b.two();
                b.lam("a", p, |b| {
                    b.lam("b", p, |b| {
                        b.lam("c", p, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            b.lam("h1", b.id(two, b.app2(r1, a, bv), b.two_one()), |b| {
                                b.lam(
                                    "h2",
                                    b.id(two, b.app2(r2, b.var("b"), b.var("c")), b.two_one()),
                                    |b| {
                                        let a = b.var("a");
                                        let bv = b.var("b");
                                        let cv = b.var("c");
                                        let acc1 = if r1_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let acc2 = if r2_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let acc3 = if r3_strict {
                                            b.c0(cmp_eq)
                                        } else {
                                            b.c0(cmp_lt)
                                        };
                                        let c1 = b.apps(
                                            b.c0(cmp3_is_lt_true),
                                            &[
                                                b.apps(b.c0(pos_cmp_acc), &[a, bv, acc1]),
                                                b.var("h1"),
                                            ],
                                        );
                                        let c2 = b.apps(
                                            b.c0(cmp3_is_lt_true),
                                            &[
                                                b.apps(b.c0(pos_cmp_acc), &[bv, cv, acc2]),
                                                b.var("h2"),
                                            ],
                                        );
                                        let comb = b.lam("p1", b.id(c, acc1, b.c0(cmp_lt)), |b| {
                                            b.lam("p2", b.id(c, acc2, b.c0(cmp_lt)), |b| {
                                                if !r3_strict {
                                                    b.refl(c, b.c0(cmp_lt))
                                                } else if r1_strict {
                                                    cmp3_disc(
                                                        b,
                                                        ops,
                                                        1,
                                                        0,
                                                        b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)),
                                                        b.var("p1"),
                                                    )
                                                } else {
                                                    cmp3_disc(
                                                        b,
                                                        ops,
                                                        1,
                                                        0,
                                                        b.id(c, b.c0(cmp_eq), b.c0(cmp_lt)),
                                                        b.var("p2"),
                                                    )
                                                }
                                            })
                                        });
                                        let c3 = b.apps(
                                            b.c0(pos_cmp_acc_trans),
                                            &[a, bv, cv, acc1, acc2, acc3, c1, c2, comb],
                                        );
                                        let f = b.lam("_c", c, |b| b.app1(cmp3_is_lt, b.var("_c")));
                                        b.cong(
                                            c,
                                            two,
                                            f,
                                            b.apps(b.c0(pos_cmp_acc), &[a, cv, acc3]),
                                            b.c0(cmp_lt),
                                            c3,
                                        )
                                    },
                                )
                            })
                        })
                    })
                })
            },
        )
    };
    let pos_le_trans = emit_pos_trans(arena, declarations, false, false)?;
    let pos_lt_trans = emit_pos_trans(arena, declarations, true, true)?;
    let pos_lt_le_trans = emit_pos_trans(arena, declarations, true, false)?;
    let pos_le_lt_trans = emit_pos_trans(arena, declarations, false, true)?;

    // Now lift to BinInt (3-constructor case splits, no recursion!)
    let bin_case = |b: &Builder<'_>,
                    motive: TermHandle,
                    scrutinee: TermHandle,
                    cz: TermHandle,
                    cp: TermHandle,
                    cn: TermHandle| {
        let rec = b.c_level(bin_int_rec, 0);
        b.apps(rec, &[motive, cz, cp, cn, scrutinee])
    };

    // 8. bin_eq_sym : Π(a b : BinInt). Id Two (bin_eq a b) (bin_eq b a)
    let bin_eq_sym = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.id(
                        b.two(),
                        b.app2(bin_eq, b.var("a"), b.var("b")),
                        b.app2(bin_eq, b.var("b"), b.var("a")),
                    )
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let two = b.two();
            b.lam("a", bi, |b| {
                let ma = b.lam("a_", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.id(
                            two,
                            b.app2(bin_eq, b.var("a_"), b.var("b")),
                            b.app2(bin_eq, b.var("b"), b.var("a_")),
                        )
                    })
                });
                let cz = b.lam("b", bi, |b| {
                    let mb = b.lam("b_", bi, |b| {
                        b.id(
                            two,
                            b.app2(bin_eq, b.c0(bin_zero), b.var("b_")),
                            b.app2(bin_eq, b.var("b_"), b.c0(bin_zero)),
                        )
                    });
                    bin_case(
                        b,
                        mb,
                        b.var("b"),
                        b.refl(two, b.two_one()),
                        b.lam("_", p, |b| b.refl(two, b.two_zero())),
                        b.lam("_", p, |b| b.refl(two, b.two_zero())),
                    )
                });
                let cp = b.lam("pa", p, |b| {
                    b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            let xa = b.app1(bin_pos_ctor, b.var("pa"));
                            b.id(
                                two,
                                b.app2(bin_eq, xa, b.var("b_")),
                                b.app2(bin_eq, b.var("b_"), xa),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            b.refl(two, b.two_zero()),
                            b.lam("pb", p, |b| b.app2(pos_eq_sym, b.var("pa"), b.var("pb"))),
                            b.lam("_", p, |b| b.refl(two, b.two_zero())),
                        )
                    })
                });
                let cn = b.lam("pa", p, |b| {
                    b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            let xa = b.app1(bin_neg_ctor, b.var("pa"));
                            b.id(
                                two,
                                b.app2(bin_eq, xa, b.var("b_")),
                                b.app2(bin_eq, b.var("b_"), xa),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            b.refl(two, b.two_zero()),
                            b.lam("_", p, |b| b.refl(two, b.two_zero())),
                            b.lam("pb", p, |b| b.app2(pos_eq_sym, b.var("pa"), b.var("pb"))),
                        )
                    })
                });
                bin_case(b, ma, b.var("a"), cz, cp, cn)
            })
        },
    )?;

    // 9. bin_eq_true_to_id : Π(a b : BinInt). Id Two (bin_eq a b) One -> Id BinInt a b
    let bin_eq_true_to_id = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.arrow(
                        b.id(b.two(), b.app2(bin_eq, b.var("a"), b.var("b")), b.two_one()),
                        b.id(bi, b.var("a"), b.var("b")),
                    )
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let p = b.c0(bin_pos);
            let two = b.two();
            let abs = |b: &Builder<'_>, a: TermHandle, bv: TermHandle| {
                b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| {
                    two_disc(
                        b,
                        false,
                        b.id(bi, b.shift(a, 0, 1), b.shift(bv, 0, 1)),
                        b.var("h"),
                    )
                })
            };
            b.lam("a", bi, |b| {
                let ma = b.lam("a_", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.arrow(
                            b.id(two, b.app2(bin_eq, b.var("a_"), b.var("b")), b.two_one()),
                            b.id(bi, b.var("a_"), b.var("b")),
                        )
                    })
                });
                let cz = b.lam("b", bi, |b| {
                    let mb = b.lam("b_", bi, |b| {
                        b.arrow(
                            b.id(
                                two,
                                b.app2(bin_eq, b.c0(bin_zero), b.var("b_")),
                                b.two_one(),
                            ),
                            b.id(bi, b.c0(bin_zero), b.var("b_")),
                        )
                    });
                    bin_case(
                        b,
                        mb,
                        b.var("b"),
                        b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                            b.refl(bi, b.c0(bin_zero))
                        }),
                        b.lam("pb", p, |b| {
                            abs(b, b.c0(bin_zero), b.app1(bin_pos_ctor, b.var("pb")))
                        }),
                        b.lam("pb", p, |b| {
                            abs(b, b.c0(bin_zero), b.app1(bin_neg_ctor, b.var("pb")))
                        }),
                    )
                });
                let same_sign = |b: &Builder<'_>, ctor: u32, is_pos: bool| {
                    b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(bin_eq, xa, b.var("b_")), b.two_one()),
                                    b.id(bi, xa, b.var("b_")),
                                )
                            });
                            let match_branch = b.lam("pb", p, |b| {
                                let pa = b.var("pa");
                                let pb = b.var("pb");
                                b.lam("h", b.id(two, b.app2(pos_eq, pa, pb), b.two_one()), |b| {
                                    let pa = b.var("pa");
                                    let pb = b.var("pb");
                                    let eq_p =
                                        b.apps(b.c0(pos_eq_true_to_id), &[pa, pb, b.var("h")]);
                                    let f = b.lam("_z", p, |b| b.app1(ctor, b.var("_z")));
                                    b.cong(p, bi, f, pa, pb, eq_p)
                                })
                            });
                            let mismatch_p = b.lam("pb", p, |b| {
                                abs(
                                    b,
                                    b.app1(ctor, b.var("pa")),
                                    b.app1(bin_pos_ctor, b.var("pb")),
                                )
                            });
                            let mismatch_n = b.lam("pb", p, |b| {
                                abs(
                                    b,
                                    b.app1(ctor, b.var("pa")),
                                    b.app1(bin_neg_ctor, b.var("pb")),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                abs(b, xa, b.c0(bin_zero)),
                                if is_pos { match_branch } else { mismatch_p },
                                if !is_pos { match_branch } else { mismatch_n },
                            )
                        })
                    })
                };
                bin_case(
                    b,
                    ma,
                    b.var("a"),
                    cz,
                    same_sign(b, bin_pos_ctor, true),
                    same_sign(b, bin_neg_ctor, false),
                )
            })
        },
    )?;

    // 10. bin_eq_to_le & bin_lt_to_le
    let emit_bin_weaken = |arena: &mut TermArena,
                           declarations: &mut Vec<Declaration>,
                           is_lt: bool|
     -> Option<u32> {
        let src = if is_lt { bin_lt } else { bin_eq };
        let pos_w = if is_lt { pos_lt_to_le } else { pos_eq_to_le };
        push_def(
            arena,
            declarations,
            |b| {
                let bi = b.c0(bin_int);
                let two = b.two();
                b.pi("a", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.arrow(
                            b.id(two, b.app2(src, b.var("a"), b.var("b")), b.two_one()),
                            b.id(two, b.app2(bin_le, b.var("a"), b.var("b")), b.two_one()),
                        )
                    })
                })
            },
            |b| {
                let bi = b.c0(bin_int);
                let p = b.c0(bin_pos);
                let two = b.two();
                let trivial_one = |b: &Builder<'_>| {
                    b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                        b.refl(two, b.two_one())
                    })
                };
                let trivial_zero_ok = |b: &Builder<'_>| {
                    b.lam("_h", b.id(two, b.two_zero(), b.two_one()), |b| {
                        b.refl(two, b.two_one())
                    })
                };
                let trivial_absurd = |b: &Builder<'_>| {
                    b.lam("h", b.id(two, b.two_zero(), b.two_one()), |b| b.var("h"))
                };
                b.lam("a", bi, |b| {
                    let ma = b.lam("a_", bi, |b| {
                        b.pi("b", bi, |b| {
                            b.arrow(
                                b.id(two, b.app2(src, b.var("a_"), b.var("b")), b.two_one()),
                                b.id(two, b.app2(bin_le, b.var("a_"), b.var("b")), b.two_one()),
                            )
                        })
                    });
                    let cz = b.lam("b", bi, |b| {
                        let mb = b.lam("b_", bi, |b| {
                            b.arrow(
                                b.id(two, b.app2(src, b.c0(bin_zero), b.var("b_")), b.two_one()),
                                b.id(
                                    two,
                                    b.app2(bin_le, b.c0(bin_zero), b.var("b_")),
                                    b.two_one(),
                                ),
                            )
                        });
                        bin_case(
                            b,
                            mb,
                            b.var("b"),
                            if is_lt {
                                trivial_zero_ok(b)
                            } else {
                                trivial_one(b)
                            },
                            b.lam("_", p, |b| {
                                if is_lt {
                                    trivial_one(b)
                                } else {
                                    trivial_zero_ok(b)
                                }
                            }),
                            b.lam("_", p, trivial_absurd),
                        )
                    });
                    let cp = b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(bin_pos_ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(src, xa, b.var("b_")), b.two_one()),
                                    b.id(two, b.app2(bin_le, xa, b.var("b_")), b.two_one()),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                trivial_absurd(b),
                                b.lam("pb", p, |b| b.app2(pos_w, b.var("pa"), b.var("pb"))),
                                b.lam("_", p, trivial_absurd),
                            )
                        })
                    });
                    let cn = b.lam("pa", p, |b| {
                        b.lam("b", bi, |b| {
                            let xa = b.app1(bin_neg_ctor, b.var("pa"));
                            let mb = b.lam("b_", bi, |b| {
                                let xa = b.shift(xa, 0, 1);
                                b.arrow(
                                    b.id(two, b.app2(src, xa, b.var("b_")), b.two_one()),
                                    b.id(two, b.app2(bin_le, xa, b.var("b_")), b.two_one()),
                                )
                            });
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                if is_lt {
                                    trivial_one(b)
                                } else {
                                    trivial_zero_ok(b)
                                },
                                b.lam("_", p, |b| {
                                    if is_lt {
                                        trivial_one(b)
                                    } else {
                                        trivial_zero_ok(b)
                                    }
                                }),
                                b.lam("pb", p, |b| {
                                    if is_lt {
                                        b.app2(pos_lt_to_le, b.var("pb"), b.var("pa"))
                                    } else {
                                        let pa = b.var("pa");
                                        let pb = b.var("pb");
                                        b.lam(
                                            "h",
                                            b.id(two, b.app2(pos_eq, pa, pb), b.two_one()),
                                            |b| {
                                                let pa = b.var("pa");
                                                let pb = b.var("pb");
                                                let sym = b.app2(pos_eq_sym, pb, pa);
                                                let h_ba = b.trans(
                                                    two,
                                                    b.app2(pos_eq, pb, pa),
                                                    b.app2(pos_eq, pa, pb),
                                                    b.two_one(),
                                                    sym,
                                                    b.var("h"),
                                                );
                                                b.apps(b.c0(pos_eq_to_le), &[pb, pa, h_ba])
                                            },
                                        )
                                    }
                                }),
                            )
                        })
                    });
                    bin_case(b, ma, b.var("a"), cz, cp, cn)
                })
            },
        )
    };
    let bin_eq_to_le = emit_bin_weaken(arena, declarations, false)?;
    let bin_lt_to_le = emit_bin_weaken(arena, declarations, true)?;

    // 11. bin_eq_trans : via `bin_eq_true_to_id` + `transport`!
    let bin_eq_trans = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            let two = b.two();
            b.pi("a", bi, |b| {
                b.pi("b", bi, |b| {
                    b.pi("c", bi, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        let cv = b.var("c");
                        b.arrow(
                            b.id(two, b.app2(bin_eq, a, bv), b.two_one()),
                            b.arrow(
                                b.id(two, b.app2(bin_eq, bv, cv), b.two_one()),
                                b.id(two, b.app2(bin_eq, a, cv), b.two_one()),
                            ),
                        )
                    })
                })
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            let two = b.two();
            b.lam("a", bi, |b| {
                b.lam("b", bi, |b| {
                    b.lam("c", bi, |b| {
                        let a = b.var("a");
                        let bv = b.var("b");
                        b.lam("h1", b.id(two, b.app2(bin_eq, a, bv), b.two_one()), |b| {
                            b.lam(
                                "h2",
                                b.id(two, b.app2(bin_eq, b.var("b"), b.var("c")), b.two_one()),
                                |b| {
                                    let a = b.var("a");
                                    let bv = b.var("b");
                                    let eq_ab =
                                        b.apps(b.c0(bin_eq_true_to_id), &[a, bv, b.var("h1")]);
                                    let eq_ba = b.sym(bi, a, bv, eq_ab);
                                    let pred = b.lam("w", bi, |b| {
                                        b.id(
                                            two,
                                            b.app2(bin_eq, b.var("w"), b.var("c")),
                                            b.two_one(),
                                        )
                                    });
                                    b.transport(bi, pred, bv, a, eq_ba, b.var("h2"))
                                },
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 12. bin_le_trans, bin_lt_trans, bin_lt_le_trans, bin_le_lt_trans
    //     3x3x3 tag case split on (a, b, c) ∈ {BZero, BPos, BNeg}!
    #[derive(Clone, Copy, PartialEq, Eq)]
    enum Tag {
        Neg,
        Zero,
        Pos,
    }
    let eval_bin_tag = |strict: bool, x: Tag, y: Tag| -> Option<bool> {
        use Tag::*;
        match (x, y) {
            (Neg, Zero) | (Neg, Pos) | (Zero, Pos) => Some(true),
            (Zero, Neg) | (Pos, Neg) | (Pos, Zero) => Some(false),
            (Zero, Zero) => Some(!strict),
            (Pos, Pos) | (Neg, Neg) => None,
        }
    };
    let emit_bin_trans = |arena: &mut TermArena,
                          declarations: &mut Vec<Declaration>,
                          r1_strict: bool,
                          r2_strict: bool|
     -> Option<u32> {
        let r1 = if r1_strict { bin_lt } else { bin_le };
        let r2 = if r2_strict { bin_lt } else { bin_le };
        let r3_strict = r1_strict || r2_strict;
        let r3 = if r3_strict { bin_lt } else { bin_le };
        let pos_tr_fwd = match (r1_strict, r2_strict) {
            (false, false) => pos_le_trans,
            (true, true) => pos_lt_trans,
            (true, false) => pos_lt_le_trans,
            (false, true) => pos_le_lt_trans,
        };
        // For (Neg, Neg, Neg), order reverses: (-a R1 -b) is (b R1 a) and (-b R2 -c) is (c R2 b),
        // so we prove (c R3 a) using (c R2 b) and (b R1 a)!
        let pos_tr_rev = match (r2_strict, r1_strict) {
            (false, false) => pos_le_trans,
            (true, true) => pos_lt_trans,
            (true, false) => pos_lt_le_trans,
            (false, true) => pos_le_lt_trans,
        };
        push_def(
            arena,
            declarations,
            |b| {
                let bi = b.c0(bin_int);
                let two = b.two();
                b.pi("a", bi, |b| {
                    b.pi("b", bi, |b| {
                        b.pi("c", bi, |b| {
                            let a = b.var("a");
                            let bv = b.var("b");
                            let cv = b.var("c");
                            b.arrow(
                                b.id(two, b.app2(r1, a, bv), b.two_one()),
                                b.arrow(
                                    b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                    b.id(two, b.app2(r3, a, cv), b.two_one()),
                                ),
                            )
                        })
                    })
                })
            },
            |b| {
                let bi = b.c0(bin_int);
                let p = b.c0(bin_pos);
                let two = b.two();
                let term_of = |b: &Builder<'_>, t: Tag, name: &'static str| match t {
                    Tag::Zero => b.c0(bin_zero),
                    Tag::Pos => b.app1(bin_pos_ctor, b.var(name)),
                    Tag::Neg => b.app1(bin_neg_ctor, b.var(name)),
                };
                let leaf = |b: &Builder<'_>, ta: Tag, tb: Tag, tc: Tag| {
                    let av = term_of(b, ta, "pa");
                    let bv = term_of(b, tb, "pb");
                    let cv = term_of(b, tc, "pc");
                    let h1_ty = b.id(two, b.app2(r1, av, bv), b.two_one());
                    let h2_ty = b.id(two, b.app2(r2, bv, cv), b.two_one());
                    let goal = b.id(two, b.app2(r3, av, cv), b.two_one());
                    b.lam("h1", h1_ty, |b| {
                        b.lam("h2", b.shift(h2_ty, 0, 1), |b| {
                            let goal = b.shift(goal, 0, 2);
                            match (
                                eval_bin_tag(r1_strict, ta, tb),
                                eval_bin_tag(r2_strict, tb, tc),
                                eval_bin_tag(r3_strict, ta, tc),
                            ) {
                                (Some(false), _, _) => two_disc(b, false, goal, b.var("h1")),
                                (_, Some(false), _) => two_disc(b, false, goal, b.var("h2")),
                                (_, _, Some(true)) => b.refl(two, b.two_one()),
                                (None, None, None) if ta == Tag::Pos => b.apps(
                                    b.c0(pos_tr_fwd),
                                    &[
                                        b.var("pa"),
                                        b.var("pb"),
                                        b.var("pc"),
                                        b.var("h1"),
                                        b.var("h2"),
                                    ],
                                ),
                                (None, None, None) if ta == Tag::Neg => b.apps(
                                    b.c0(pos_tr_rev),
                                    &[
                                        b.var("pc"),
                                        b.var("pb"),
                                        b.var("pa"),
                                        b.var("h2"),
                                        b.var("h1"),
                                    ],
                                ),
                                _ => unreachable!("bin_int transitivity tag table is complete"),
                            }
                        })
                    })
                };
                b.lam("a", bi, |b| {
                    let ma = b.lam("a_", bi, |b| {
                        b.pi("b", bi, |b| {
                            b.pi("c", bi, |b| {
                                let a = b.var("a_");
                                let bv = b.var("b");
                                let cv = b.var("c");
                                b.arrow(
                                    b.id(two, b.app2(r1, a, bv), b.two_one()),
                                    b.arrow(
                                        b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                        b.id(two, b.app2(r3, a, cv), b.two_one()),
                                    ),
                                )
                            })
                        })
                    });
                    let for_a = |b: &Builder<'_>, ta: Tag| {
                        b.lam("b", bi, |b| {
                            let mb = b.lam("b_", bi, |b| {
                                b.pi("c", bi, |b| {
                                    let a = term_of(b, ta, "pa");
                                    let bv = b.var("b_");
                                    let cv = b.var("c");
                                    b.arrow(
                                        b.id(two, b.app2(r1, a, bv), b.two_one()),
                                        b.arrow(
                                            b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                            b.id(two, b.app2(r3, a, cv), b.two_one()),
                                        ),
                                    )
                                })
                            });
                            let for_b = |b: &Builder<'_>, tb: Tag| {
                                b.lam("c", bi, |b| {
                                    let mc = b.lam("c_", bi, |b| {
                                        let a = term_of(b, ta, "pa");
                                        let bv = term_of(b, tb, "pb");
                                        let cv = b.var("c_");
                                        b.arrow(
                                            b.id(two, b.app2(r1, a, bv), b.two_one()),
                                            b.arrow(
                                                b.id(two, b.app2(r2, bv, cv), b.two_one()),
                                                b.id(two, b.app2(r3, a, cv), b.two_one()),
                                            ),
                                        )
                                    });
                                    bin_case(
                                        b,
                                        mc,
                                        b.var("c"),
                                        leaf(b, ta, tb, Tag::Zero),
                                        b.lam("pc", p, |b| leaf(b, ta, tb, Tag::Pos)),
                                        b.lam("pc", p, |b| leaf(b, ta, tb, Tag::Neg)),
                                    )
                                })
                            };
                            bin_case(
                                b,
                                mb,
                                b.var("b"),
                                for_b(b, Tag::Zero),
                                b.lam("pb", p, |b| for_b(b, Tag::Pos)),
                                b.lam("pb", p, |b| for_b(b, Tag::Neg)),
                            )
                        })
                    };
                    bin_case(
                        b,
                        ma,
                        b.var("a"),
                        for_a(b, Tag::Zero),
                        b.lam("pa", p, |b| for_a(b, Tag::Pos)),
                        b.lam("pa", p, |b| for_a(b, Tag::Neg)),
                    )
                })
            },
        )
    };
    let bin_le_trans = emit_bin_trans(arena, declarations, false, false)?;
    let bin_lt_trans = emit_bin_trans(arena, declarations, true, true)?;
    let bin_lt_le_trans = emit_bin_trans(arena, declarations, true, false)?;
    let bin_le_lt_trans = emit_bin_trans(arena, declarations, false, true)?;

    // 13. bin_pos_ne_zero & bin_neg_ne_zero
    let bin_pos_ne_zero = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("p", b.c0(bin_pos), |b| {
                b.arrow(
                    b.id(bi, b.app1(bin_pos_ctor, b.var("p")), b.c0(bin_zero)),
                    b.empty(),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            b.lam("p", b.c0(bin_pos), |b| {
                let lhs = b.app1(bin_pos_ctor, b.var("p"));
                b.lam("h", b.id(bi, lhs, b.c0(bin_zero)), |b| {
                    bin_nonzero_ne_zero(b, ops, true, b.app1(bin_pos_ctor, b.var("p")), b.var("h"))
                })
            })
        },
    )?;
    let bin_neg_ne_zero = push_def(
        arena,
        declarations,
        |b| {
            let bi = b.c0(bin_int);
            b.pi("p", b.c0(bin_pos), |b| {
                b.arrow(
                    b.id(bi, b.app1(bin_neg_ctor, b.var("p")), b.c0(bin_zero)),
                    b.empty(),
                )
            })
        },
        |b| {
            let bi = b.c0(bin_int);
            b.lam("p", b.c0(bin_pos), |b| {
                let lhs = b.app1(bin_neg_ctor, b.var("p"));
                b.lam("h", b.id(bi, lhs, b.c0(bin_zero)), |b| {
                    bin_nonzero_ne_zero(b, ops, false, b.app1(bin_neg_ctor, b.var("p")), b.var("h"))
                })
            })
        },
    )?;

    Some(BinaryOrderLaws {
        bin_eq_sym,
        bin_eq_true_to_id,
        bin_eq_to_le,
        bin_lt_to_le,
        bin_eq_trans,
        bin_le_trans,
        bin_lt_trans,
        bin_lt_le_trans,
        bin_le_lt_trans,
        bin_pos_ne_zero,
        bin_neg_ne_zero,
    })
}

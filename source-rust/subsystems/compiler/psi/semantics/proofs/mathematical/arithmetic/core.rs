// Emits the `Nat` and `Int` (`NonNeg Nat | NegSucc Nat`) inductives, core arithmetic
// operations (`add`, `sub`, `mul`, `double`, `odd`), and witness-carrying `int_le`/`int_lt`
// order types (`IntegerCore`).

use super::*;

pub(super) fn emit_core(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
) -> Option<IntegerCore> {
    // 1. Inductive Nat := Zero | Succ Nat
    let nat = push_inductive(arena, declarations, plain_nat_shape())?;
    let (nat_zero, nat_succ, nat_rec) = (nat + 1, nat + 2, nat + 3);
    let nat_term = arena.insert(Term::Constant {
        declaration: nat,
        levels: Vec::new(),
    });

    // 2. Inductive Int := NonNeg Nat | NegSucc Nat
    let int = push_inductive(arena, declarations, plain_int_shape(nat_term))?;
    let (int_nonneg, int_negsucc, int_rec) = (int + 1, int + 2, int + 3);

    // 3. nat_add : Nat -> Nat -> Nat
    //    nat_add 0 b = b
    //    nat_add (S a) b = S (nat_add a b)
    let nat_add = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(nat);
            let nn = b.arrow(n, n);
            b.arrow(n, nn)
        },
        |b| {
            let n = b.c0(nat);
            let rec = b.c_level(nat_rec, 0);
            let motive = b.lam("_", n, |b| b.arrow(n, n));
            let z_case = b.lam("y", n, |b| b.var("y"));
            let s_case = b.lam("_a", n, |b| {
                let ih_ty = b.arrow(n, n);
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let ih = b.var("ih");
                        let y = b.var("y");
                        let rest = b.apps(ih, &[y]);
                        b.app1(nat_succ, rest)
                    })
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(rec, &[motive, z_case, s_case, x])
            })
        },
    )?;

    // 3b. nat_double : Nat -> Nat
    //     nat_double 0 = 0
    //     nat_double (S n) = S (S (nat_double n))
    let nat_double = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(nat);
            b.arrow(n, n)
        },
        |b| {
            let n = b.c0(nat);
            let rec = b.c_level(nat_rec, 0);
            let motive = b.lam("_", n, |_| n);
            let z_case = b.c0(nat_zero);
            let s_case = b.lam("_a", n, |b| {
                b.lam("ih", n, |b| {
                    let ih = b.var("ih");
                    let s1 = b.app1(nat_succ, ih);
                    b.app1(nat_succ, s1)
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(rec, &[motive, z_case, s_case, x])
            })
        },
    )?;

    // 4. nat_mul : Nat -> Nat -> Nat
    //    nat_mul 0 b = 0
    //    nat_mul (S a) b = nat_add b (nat_mul a b)
    let nat_mul = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(nat);
            let nn = b.arrow(n, n);
            b.arrow(n, nn)
        },
        |b| {
            let n = b.c0(nat);
            let rec = b.c_level(nat_rec, 0);
            let motive = b.lam("_", n, |b| b.arrow(n, n));
            let z_case = b.lam("_y", n, |b| b.c0(nat_zero));
            let s_case = b.lam("_a", n, |b| {
                let ih_ty = b.arrow(n, n);
                b.lam("ih", ih_ty, |b| {
                    b.lam("y", n, |b| {
                        let ih = b.var("ih");
                        let y = b.var("y");
                        let rest = b.apps(ih, &[y]);
                        b.app2(nat_add, y, rest)
                    })
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(rec, &[motive, z_case, s_case, x])
            })
        },
    )?;

    // 5. int_zero = NonNeg 0, int_one = NonNeg 1, int_neg_one = NegSucc 0, int_neg_two = NegSucc 1
    let int_zero = push_def(
        arena,
        declarations,
        |b| b.c0(int),
        |b| {
            let z = b.c0(nat_zero);
            b.app1(int_nonneg, z)
        },
    )?;
    let int_one = push_def(
        arena,
        declarations,
        |b| b.c0(int),
        |b| {
            let z = b.c0(nat_zero);
            let one = b.app1(nat_succ, z);
            b.app1(int_nonneg, one)
        },
    )?;
    let int_neg_one = push_def(
        arena,
        declarations,
        |b| b.c0(int),
        |b| {
            let z = b.c0(nat_zero);
            b.app1(int_negsucc, z)
        },
    )?;
    let int_neg_two = push_def(
        arena,
        declarations,
        |b| b.c0(int),
        |b| {
            let z = b.c0(nat_zero);
            let one = b.app1(nat_succ, z);
            b.app1(int_negsucc, one)
        },
    )?;

    // 6. int_succ : Int -> Int
    //    NonNeg n => NonNeg (Succ n)
    //    NegSucc Zero => NonNeg Zero
    //    NegSucc (Succ n) => NegSucc n
    let int_succ = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            b.arrow(i, i)
        },
        |b| {
            let n = b.c0(nat);
            let i = b.c0(int);
            let irec = b.c_level(int_rec, 0);
            let nrec = b.c_level(nat_rec, 0);
            let imotive = b.lam("_", i, |_| i);
            let nonneg_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(nat_succ, k);
                b.app1(int_nonneg, sk)
            });
            let negsucc_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("_", n, |_| i);
                let z = b.c0(int_zero);
                let s = b.lam("m", n, |b| {
                    b.lam("_ih", i, |b| {
                        let m = b.var("m");
                        b.app1(int_negsucc, m)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg_case, negsucc_case, x])
            })
        },
    )?;

    // 7. int_pred : Int -> Int
    //    NonNeg Zero => NegSucc Zero
    //    NonNeg (Succ n) => NonNeg n
    //    NegSucc n => NegSucc (Succ n)
    let int_pred = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            b.arrow(i, i)
        },
        |b| {
            let n = b.c0(nat);
            let i = b.c0(int);
            let irec = b.c_level(int_rec, 0);
            let nrec = b.c_level(nat_rec, 0);
            let imotive = b.lam("_", i, |_| i);
            let nonneg_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("_", n, |_| i);
                let z = b.c0(int_neg_one);
                let s = b.lam("m", n, |b| {
                    b.lam("_ih", i, |b| {
                        let m = b.var("m");
                        b.app1(int_nonneg, m)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(nat_succ, k);
                b.app1(int_negsucc, sk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg_case, negsucc_case, x])
            })
        },
    )?;

    // 8. int_neg : Int -> Int
    //    NonNeg Zero => NonNeg Zero
    //    NonNeg (Succ n) => NegSucc n
    //    NegSucc n => NonNeg (Succ n)
    let int_neg = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            b.arrow(i, i)
        },
        |b| {
            let n = b.c0(nat);
            let i = b.c0(int);
            let irec = b.c_level(int_rec, 0);
            let nrec = b.c_level(nat_rec, 0);
            let imotive = b.lam("_", i, |_| i);
            let nonneg_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let nmotive = b.lam("_", n, |_| i);
                let z = b.c0(int_zero);
                let s = b.lam("m", n, |b| {
                    b.lam("_ih", i, |b| {
                        let m = b.var("m");
                        b.app1(int_negsucc, m)
                    })
                });
                b.apps(nrec, &[nmotive, z, s, k])
            });
            let negsucc_case = b.lam("k", n, |b| {
                let k = b.var("k");
                let sk = b.app1(nat_succ, k);
                b.app1(int_nonneg, sk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[imotive, nonneg_case, negsucc_case, x])
            })
        },
    )?;

    // 9. int_add_nat : Int -> Nat -> Int
    //    int_add_nat a 0 = a
    //    int_add_nat a (S n) = int_succ (int_add_nat a n)
    let int_add_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let ni = b.arrow(n, i);
            b.arrow(i, ni)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let nrec = b.c_level(nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    let a = b.var("a");
                    let k = b.var("k");
                    let motive = b.lam("_", n, |_| i);
                    let s = b.lam("_m", n, |b| {
                        b.lam("ih", i, |b| {
                            let ih = b.var("ih");
                            b.app1(int_succ, ih)
                        })
                    });
                    b.apps(nrec, &[motive, a, s, k])
                })
            })
        },
    )?;

    // 10. int_sub_nat : Int -> Nat -> Int
    //     int_sub_nat a 0 = a
    //     int_sub_nat a (S n) = int_pred (int_sub_nat a n)
    let int_sub_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let ni = b.arrow(n, i);
            b.arrow(i, ni)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let nrec = b.c_level(nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    let a = b.var("a");
                    let k = b.var("k");
                    let motive = b.lam("_", n, |_| i);
                    let s = b.lam("_m", n, |b| {
                        b.lam("ih", i, |b| {
                            let ih = b.var("ih");
                            b.app1(int_pred, ih)
                        })
                    });
                    b.apps(nrec, &[motive, a, s, k])
                })
            })
        },
    )?;

    // 11. int_add : Int -> Int -> Int
    //     int_add a (NonNeg n) = int_add_nat a n
    //     int_add a (NegSucc n) = int_pred (int_sub_nat a n)
    let int_add = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let ii = b.arrow(i, i);
            b.arrow(i, ii)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let irec = b.c_level(int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let y = b.var("y");
                    let motive = b.lam("_", i, |_| i);
                    let nonneg = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        b.app2(int_add_nat, a, k)
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let sub = b.app2(int_sub_nat, a, k);
                        b.app1(int_pred, sub)
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, y])
                })
            })
        },
    )?;

    // 12. int_sub : Int -> Int -> Int := λ a y. int_add a (int_neg y)
    let int_sub = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let ii = b.arrow(i, i);
            b.arrow(i, ii)
        },
        |b| {
            let i = b.c0(int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let ny = b.app1(int_neg, y);
                    b.app2(int_add, a, ny)
                })
            })
        },
    )?;

    // 13. int_mul_nat : Int -> Nat -> Int
    //     int_mul_nat a 0 = 0
    //     int_mul_nat a (S n) = int_add (int_mul_nat a n) a
    let int_mul_nat = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let ni = b.arrow(n, i);
            b.arrow(i, ni)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let nrec = b.c_level(nat_rec, 0);
            b.lam("a", i, |b| {
                b.lam("k", n, |b| {
                    let k = b.var("k");
                    let motive = b.lam("_", n, |_| i);
                    let z = b.c0(int_zero);
                    let s = b.lam("_m", n, |b| {
                        b.lam("ih", i, |b| {
                            let ih = b.var("ih");
                            let a = b.var("a");
                            b.app2(int_add, ih, a)
                        })
                    });
                    b.apps(nrec, &[motive, z, s, k])
                })
            })
        },
    )?;

    // 14. int_mul : Int -> Int -> Int
    //     int_mul a (NonNeg n) = int_mul_nat a n
    //     int_mul a (NegSucc n) = int_neg (int_add (int_mul_nat a n) a)
    let int_mul = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let ii = b.arrow(i, i);
            b.arrow(i, ii)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let irec = b.c_level(int_rec, 0);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let y = b.var("y");
                    let motive = b.lam("_", i, |_| i);
                    let nonneg = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        b.app2(int_mul_nat, a, k)
                    });
                    let negsucc = b.lam("k", n, |b| {
                        let a = b.var("a");
                        let k = b.var("k");
                        let m = b.app2(int_mul_nat, a, k);
                        let sum = b.app2(int_add, m, a);
                        b.app1(int_neg, sum)
                    });
                    b.apps(irec, &[motive, nonneg, negsucc, y])
                })
            })
        },
    )?;

    // 15. int_double : Int -> Int
    //     int_double (NonNeg k) = NonNeg (nat_double k)
    //     int_double (NegSucc k) = NegSucc (Succ (nat_double k))
    //     Weak-head normalizing a k-bit numeral only steps through its outer
    //     Int constructors (O(k) steps) without forcing nat_double to unary.
    let int_double = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            b.arrow(i, i)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let irec = b.c_level(int_rec, 0);
            let motive = b.lam("_", i, |_| i);
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(nat_double, k);
                b.app1(int_nonneg, dk)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(nat_double, k);
                let sdk = b.app1(nat_succ, dk);
                b.app1(int_negsucc, sdk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 16. int_odd : Int -> Int
    //     int_odd (NonNeg k) = NonNeg (Succ (nat_double k))
    //     int_odd (NegSucc k) = NegSucc (nat_double k)
    let int_odd = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            b.arrow(i, i)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            let irec = b.c_level(int_rec, 0);
            let motive = b.lam("_", i, |_| i);
            let nonneg = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(nat_double, k);
                let sdk = b.app1(nat_succ, dk);
                b.app1(int_nonneg, sdk)
            });
            let negsucc = b.lam("k", n, |b| {
                let k = b.var("k");
                let dk = b.app1(nat_double, k);
                b.app1(int_negsucc, dk)
            });
            b.lam("x", i, |b| {
                let x = b.var("x");
                b.apps(irec, &[motive, nonneg, negsucc, x])
            })
        },
    )?;

    // 17. int_le : Int -> Int -> Type 0
    //     int_le a b := Σ(k : Nat). Id Int (int_add a (NonNeg k)) b
    let int_le = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let t0 = b.type_n(0);
            let it = b.arrow(i, t0);
            b.arrow(i, it)
        },
        |b| {
            let i = b.c0(int);
            let n = b.c0(nat);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    b.sigma("k", n, |b| {
                        let a = b.var("a");
                        let y = b.var("y");
                        let k = b.var("k");
                        let nk = b.app1(int_nonneg, k);
                        let lhs = b.app2(int_add, a, nk);
                        b.id(i, lhs, y)
                    })
                })
            })
        },
    )?;

    // 18. int_lt : Int -> Int -> Type 0
    //     int_lt a b := int_le (int_add a int_one) b
    let int_lt = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(int);
            let t0 = b.type_n(0);
            let it = b.arrow(i, t0);
            b.arrow(i, it)
        },
        |b| {
            let i = b.c0(int);
            b.lam("a", i, |b| {
                b.lam("y", i, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    let one = b.c0(int_one);
                    let a1 = b.app2(int_add, a, one);
                    b.app2(int_le, a1, y)
                })
            })
        },
    )?;

    Some(IntegerCore {
        nat,
        nat_zero,
        nat_succ,
        nat_rec,
        int,
        int_nonneg,
        int_negsucc,
        int_rec,
        nat_add,
        nat_double,
        nat_mul,
        int_zero,
        int_one,
        int_neg_one,
        int_neg_two,
        int_succ,
        int_pred,
        int_neg,
        int_add_nat,
        int_sub_nat,
        int_add,
        int_sub,
        int_mul_nat,
        int_mul,
        int_double,
        int_odd,
        int_le,
        int_lt,
    })
}

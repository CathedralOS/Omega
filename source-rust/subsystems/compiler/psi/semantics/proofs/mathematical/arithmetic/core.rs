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
        |builder| {
            let nat_type = builder.c0(nat);
            let nn = builder.arrow(nat_type, nat_type);
            builder.arrow(nat_type, nn)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let rec = builder.c_level(nat_rec, 0);
            let motive = builder.lam("_", nat_type, |builder| builder.arrow(nat_type, nat_type));
            let z_case = builder.lam("y", nat_type, |builder| builder.var("y"));
            let s_case = builder.lam("_a", nat_type, |builder| {
                let ih_ty = builder.arrow(nat_type, nat_type);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("y", nat_type, |builder| {
                        let ih = builder.var("ih");
                        let right_term = builder.var("y");
                        let rest = builder.apps(ih, &[right_term]);
                        builder.app1(nat_succ, rest)
                    })
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(rec, &[motive, z_case, s_case, value_term])
            })
        },
    )?;

    // 3b. nat_double : Nat -> Nat
    //     nat_double 0 = 0
    //     nat_double (S n) = S (S (nat_double n))
    let nat_double = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(nat);
            builder.arrow(nat_type, nat_type)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let rec = builder.c_level(nat_rec, 0);
            let motive = builder.lam("_", nat_type, |_| nat_type);
            let z_case = builder.c0(nat_zero);
            let s_case = builder.lam("_a", nat_type, |builder| {
                builder.lam("ih", nat_type, |builder| {
                    let ih = builder.var("ih");
                    let s1 = builder.app1(nat_succ, ih);
                    builder.app1(nat_succ, s1)
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(rec, &[motive, z_case, s_case, value_term])
            })
        },
    )?;

    // 4. nat_mul : Nat -> Nat -> Nat
    //    nat_mul 0 b = 0
    //    nat_mul (S a) b = nat_add b (nat_mul a b)
    let nat_mul = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(nat);
            let nn = builder.arrow(nat_type, nat_type);
            builder.arrow(nat_type, nn)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let rec = builder.c_level(nat_rec, 0);
            let motive = builder.lam("_", nat_type, |builder| builder.arrow(nat_type, nat_type));
            let z_case = builder.lam("_y", nat_type, |builder| builder.c0(nat_zero));
            let s_case = builder.lam("_a", nat_type, |builder| {
                let ih_ty = builder.arrow(nat_type, nat_type);
                builder.lam("ih", ih_ty, |builder| {
                    builder.lam("y", nat_type, |builder| {
                        let ih = builder.var("ih");
                        let right_term = builder.var("y");
                        let rest = builder.apps(ih, &[right_term]);
                        builder.app2(nat_add, right_term, rest)
                    })
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(rec, &[motive, z_case, s_case, value_term])
            })
        },
    )?;

    // 5. int_zero = NonNeg 0, int_one = NonNeg 1, int_neg_one = NegSucc 0, int_neg_two = NegSucc 1
    let int_zero = push_def(
        arena,
        declarations,
        |builder| builder.c0(int),
        |builder| {
            let nat_zero_term = builder.c0(nat_zero);
            builder.app1(int_nonneg, nat_zero_term)
        },
    )?;
    let int_one = push_def(
        arena,
        declarations,
        |builder| builder.c0(int),
        |builder| {
            let nat_zero_term = builder.c0(nat_zero);
            let one = builder.app1(nat_succ, nat_zero_term);
            builder.app1(int_nonneg, one)
        },
    )?;
    let int_neg_one = push_def(
        arena,
        declarations,
        |builder| builder.c0(int),
        |builder| {
            let nat_zero_term = builder.c0(nat_zero);
            builder.app1(int_negsucc, nat_zero_term)
        },
    )?;
    let int_neg_two = push_def(
        arena,
        declarations,
        |builder| builder.c0(int),
        |builder| {
            let nat_zero_term = builder.c0(nat_zero);
            let one = builder.app1(nat_succ, nat_zero_term);
            builder.app1(int_negsucc, one)
        },
    )?;

    // 6. int_succ : Int -> Int
    //    NonNeg n => NonNeg (Succ n)
    //    NegSucc Zero => NonNeg Zero
    //    NegSucc (Succ n) => NegSucc n
    let int_succ = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let int_type = builder.c0(int);
            let irec = builder.c_level(int_rec, 0);
            let nrec = builder.c_level(nat_rec, 0);
            let imotive = builder.lam("_", int_type, |_| int_type);
            let nonneg_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(nat_succ, step_nat);
                builder.app1(int_nonneg, sk)
            });
            let negsucc_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("_", nat_type, |_| int_type);
                let int_zero_term = builder.c0(int_zero);
                let succ_case = builder.lam("m", nat_type, |builder| {
                    builder.lam("_ih", int_type, |builder| {
                        let magnitude = builder.var("m");
                        builder.app1(int_negsucc, magnitude)
                    })
                });
                builder.apps(nrec, &[nmotive, int_zero_term, succ_case, step_nat])
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg_case, negsucc_case, value_term])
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
        |builder| {
            let int_type = builder.c0(int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let int_type = builder.c0(int);
            let irec = builder.c_level(int_rec, 0);
            let nrec = builder.c_level(nat_rec, 0);
            let imotive = builder.lam("_", int_type, |_| int_type);
            let nonneg_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("_", nat_type, |_| int_type);
                let neg_one_term = builder.c0(int_neg_one);
                let succ_case = builder.lam("m", nat_type, |builder| {
                    builder.lam("_ih", int_type, |builder| {
                        let magnitude = builder.var("m");
                        builder.app1(int_nonneg, magnitude)
                    })
                });
                builder.apps(nrec, &[nmotive, neg_one_term, succ_case, step_nat])
            });
            let negsucc_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(nat_succ, step_nat);
                builder.app1(int_negsucc, sk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg_case, negsucc_case, value_term])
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
        |builder| {
            let int_type = builder.c0(int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let nat_type = builder.c0(nat);
            let int_type = builder.c0(int);
            let irec = builder.c_level(int_rec, 0);
            let nrec = builder.c_level(nat_rec, 0);
            let imotive = builder.lam("_", int_type, |_| int_type);
            let nonneg_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let nmotive = builder.lam("_", nat_type, |_| int_type);
                let int_zero_term = builder.c0(int_zero);
                let succ_case = builder.lam("m", nat_type, |builder| {
                    builder.lam("_ih", int_type, |builder| {
                        let magnitude = builder.var("m");
                        builder.app1(int_negsucc, magnitude)
                    })
                });
                builder.apps(nrec, &[nmotive, int_zero_term, succ_case, step_nat])
            });
            let negsucc_case = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let sk = builder.app1(nat_succ, step_nat);
                builder.app1(int_nonneg, sk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[imotive, nonneg_case, negsucc_case, value_term])
            })
        },
    )?;

    // 9. int_add_nat : Int -> Nat -> Int
    //    int_add_nat a 0 = a
    //    int_add_nat a (S n) = int_succ (int_add_nat a n)
    let int_add_nat = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let ni = builder.arrow(nat_type, int_type);
            builder.arrow(int_type, ni)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let nrec = builder.c_level(nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let step_nat = builder.var("k");
                    let motive = builder.lam("_", nat_type, |_| int_type);
                    let succ_case = builder.lam("_m", nat_type, |builder| {
                        builder.lam("ih", int_type, |builder| {
                            let ih = builder.var("ih");
                            builder.app1(int_succ, ih)
                        })
                    });
                    builder.apps(nrec, &[motive, left_term, succ_case, step_nat])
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
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let ni = builder.arrow(nat_type, int_type);
            builder.arrow(int_type, ni)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let nrec = builder.c_level(nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let step_nat = builder.var("k");
                    let motive = builder.lam("_", nat_type, |_| int_type);
                    let succ_case = builder.lam("_m", nat_type, |builder| {
                        builder.lam("ih", int_type, |builder| {
                            let ih = builder.var("ih");
                            builder.app1(int_pred, ih)
                        })
                    });
                    builder.apps(nrec, &[motive, left_term, succ_case, step_nat])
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
        |builder| {
            let int_type = builder.c0(int);
            let ii = builder.arrow(int_type, int_type);
            builder.arrow(int_type, ii)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let irec = builder.c_level(int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let right_term = builder.var("y");
                    let motive = builder.lam("_", int_type, |_| int_type);
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        builder.app2(int_add_nat, left_term, step_nat)
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let sub = builder.app2(int_sub_nat, left_term, step_nat);
                        builder.app1(int_pred, sub)
                    });
                    builder.apps(irec, &[motive, nonneg, negsucc, right_term])
                })
            })
        },
    )?;

    // 12. int_sub : Int -> Int -> Int := λ a y. int_add a (int_neg y)
    let int_sub = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(int);
            let ii = builder.arrow(int_type, int_type);
            builder.arrow(int_type, ii)
        },
        |builder| {
            let int_type = builder.c0(int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let ny = builder.app1(int_neg, right_term);
                    builder.app2(int_add, left_term, ny)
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
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let ni = builder.arrow(nat_type, int_type);
            builder.arrow(int_type, ni)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let nrec = builder.c_level(nat_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("k", nat_type, |builder| {
                    let step_nat = builder.var("k");
                    let motive = builder.lam("_", nat_type, |_| int_type);
                    let int_zero_term = builder.c0(int_zero);
                    let succ_case = builder.lam("_m", nat_type, |builder| {
                        builder.lam("ih", int_type, |builder| {
                            let ih = builder.var("ih");
                            let left_term = builder.var("a");
                            builder.app2(int_add, ih, left_term)
                        })
                    });
                    builder.apps(nrec, &[motive, int_zero_term, succ_case, step_nat])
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
        |builder| {
            let int_type = builder.c0(int);
            let ii = builder.arrow(int_type, int_type);
            builder.arrow(int_type, ii)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let irec = builder.c_level(int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let right_term = builder.var("y");
                    let motive = builder.lam("_", int_type, |_| int_type);
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        builder.app2(int_mul_nat, left_term, step_nat)
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let step_nat = builder.var("k");
                        let mul_term = builder.app2(int_mul_nat, left_term, step_nat);
                        let sum = builder.app2(int_add, mul_term, left_term);
                        builder.app1(int_neg, sum)
                    });
                    builder.apps(irec, &[motive, nonneg, negsucc, right_term])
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
        |builder| {
            let int_type = builder.c0(int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let irec = builder.c_level(int_rec, 0);
            let motive = builder.lam("_", int_type, |_| int_type);
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(nat_double, step_nat);
                builder.app1(int_nonneg, dk)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(nat_double, step_nat);
                let sdk = builder.app1(nat_succ, dk);
                builder.app1(int_negsucc, sdk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 16. int_odd : Int -> Int
    //     int_odd (NonNeg k) = NonNeg (Succ (nat_double k))
    //     int_odd (NegSucc k) = NegSucc (nat_double k)
    let int_odd = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(int);
            builder.arrow(int_type, int_type)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            let irec = builder.c_level(int_rec, 0);
            let motive = builder.lam("_", int_type, |_| int_type);
            let nonneg = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(nat_double, step_nat);
                let sdk = builder.app1(nat_succ, dk);
                builder.app1(int_nonneg, sdk)
            });
            let negsucc = builder.lam("k", nat_type, |builder| {
                let step_nat = builder.var("k");
                let dk = builder.app1(nat_double, step_nat);
                builder.app1(int_negsucc, dk)
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 17. int_le : Int -> Int -> Type 0
    //     int_le a b := Σ(k : Nat). Id Int (int_add a (NonNeg k)) b
    let int_le = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(int);
            let t0 = builder.type_n(0);
            let it = builder.arrow(int_type, t0);
            builder.arrow(int_type, it)
        },
        |builder| {
            let int_type = builder.c0(int);
            let nat_type = builder.c0(nat);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    builder.sigma("k", nat_type, |builder| {
                        let left_term = builder.var("a");
                        let right_term = builder.var("y");
                        let step_nat = builder.var("k");
                        let nk = builder.app1(int_nonneg, step_nat);
                        let lhs = builder.app2(int_add, left_term, nk);
                        builder.id(int_type, lhs, right_term)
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
        |builder| {
            let int_type = builder.c0(int);
            let t0 = builder.type_n(0);
            let it = builder.arrow(int_type, t0);
            builder.arrow(int_type, it)
        },
        |builder| {
            let int_type = builder.c0(int);
            builder.lam("a", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    let one = builder.c0(int_one);
                    let a1 = builder.app2(int_add, left_term, one);
                    builder.app2(int_le, a1, right_term)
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

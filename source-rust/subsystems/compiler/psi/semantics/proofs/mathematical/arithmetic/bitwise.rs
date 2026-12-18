// Infinite two's-complement bitwise operations (`int_and`, `int_or`) and their
// supporting natural-number bit decomposition (`nat_lsb`, `nat_half`, `nat_bit_cons`,
// `nat_bit_op`) inside the mathematical kernel.
//
// Because `nat_half` is not structurally smaller than its argument for `Nat`
// recursion, `nat_bit_op` takes an explicit fuel parameter and `nat_and`/`nat_or`/
// `nat_and_not` pass `a + y` as fuel. `laws/nat_bits.rs` then proves fuel
// independence once fuel exceeds `max(a, y)`.
//
// On `Int`, `NonNeg a` represents non-negative integers and `NegSucc a` represents
// `-(a + 1) = ~a`. Splitting `int_and` and `int_or` across the four sign pairs
// expresses exact infinite-width two's-complement bitwise ops (agreeing with every
// fixed bit width) using only `nat_and`, `nat_or`, and `nat_and_not`.
//
// Submodules:
//   - `binary_add_laws.rs`: parity-based binary addition step lemmas (`int_add_{dd,do,od,oo}`).
//   - `laws.rs`: commutativity, zero laws, range bounds, and `2^k` block-splitting theorems.

use super::*;

pub(super) fn emit_bitwise_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    c: IntegerCore,
) -> Option<IntegerBitwiseOps> {
    // 1. nat_lsb : Nat -> Two
    //    nat_lsb 0 = 0
    //    nat_lsb (S n) = CaseTwo (nat_lsb n) [0 => 1, 1 => 0]
    let nat_lsb = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            b.arrow(n, two)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| two);
            let z = b.two_zero();
            let s = b.lam("_k", n, |b| {
                b.lam("ih", two, |b| {
                    let ih = b.var("ih");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, b.two_one(), b.two_zero(), ih)
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 2. nat_half : Nat -> Nat
    //    nat_half 0 = 0
    //    nat_half (S n) = CaseTwo (nat_lsb n) [0 => nat_half n, 1 => S (nat_half n)]
    let nat_half = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, n)
        },
        |b| {
            let n = b.c0(c.nat);
            let two = b.two();
            let nrec = b.c_level(c.nat_rec, 0);
            let motive = b.lam("_", n, |_| n);
            let z = b.c0(c.nat_zero);
            let s = b.lam("k", n, |b| {
                b.lam("ih", n, |b| {
                    let k = b.var("k");
                    let ih = b.var("ih");
                    let cm = b.lam("_", two, |_| n);
                    b.case_two(cm, ih, b.app1(c.nat_succ, ih), b.app1(nat_lsb, k))
                })
            });
            b.lam("x", n, |b| {
                let x = b.var("x");
                b.apps(nrec, &[motive, z, s, x])
            })
        },
    )?;

    // 3. nat_bit_cons : Two -> Nat -> Nat
    //    nat_bit_cons 0 q = nat_double q
    //    nat_bit_cons 1 q = S (nat_double q)
    let nat_bit_cons = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            b.arrow(two, nn)
        },
        |b| {
            let two = b.two();
            let n = b.c0(c.nat);
            b.lam("bit", two, |b| {
                b.lam("q", n, |b| {
                    let bit = b.var("bit");
                    let q = b.var("q");
                    let dq = b.app1(c.nat_double, q);
                    let cm = b.lam("_", two, |_| n);
                    b.case_two(cm, dq, b.app1(c.nat_succ, dq), bit)
                })
            })
        },
    )?;

    // 4. nat_bit_op : (Two -> Two -> Two) -> Nat -> Nat -> Nat -> Nat
    //    nat_bit_op op 0 a y = 0
    //    nat_bit_op op (S f) a y =
    //      nat_bit_cons (op (nat_lsb a) (nat_lsb y)) (nat_bit_op op f (nat_half a) (nat_half y))
    let nat_bit_op = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nn = b.arrow(n, n);
            let nnn = b.arrow(n, nn);
            let nnnn = b.arrow(n, nnn);
            b.arrow(op_ty, nnnn)
        },
        |b| {
            let two = b.two();
            let op_ty = b.arrow(two, b.arrow(two, two));
            let n = b.c0(c.nat);
            let nrec = b.c_level(c.nat_rec, 0);
            let ih_ty = b.arrow(n, b.arrow(n, n));
            b.lam("op", op_ty, |b| {
                b.lam("fuel", n, |b| {
                    let fuel = b.var("fuel");
                    let motive = b.lam("_", n, |_| ih_ty);
                    let z = b.lam("_a", n, |b| b.lam("_y", n, |b| b.c0(c.nat_zero)));
                    let s = b.lam("_f", n, |b| {
                        b.lam("ih", ih_ty, |b| {
                            b.lam("a", n, |b| {
                                b.lam("y", n, |b| {
                                    let op = b.var("op");
                                    let ih = b.var("ih");
                                    let a = b.var("a");
                                    let y = b.var("y");
                                    let bit = b.apps(op, &[b.app1(nat_lsb, a), b.app1(nat_lsb, y)]);
                                    let hi =
                                        b.apps(ih, &[b.app1(nat_half, a), b.app1(nat_half, y)]);
                                    b.app2(nat_bit_cons, bit, hi)
                                })
                            })
                        })
                    });
                    b.apps(nrec, &[motive, z, s, fuel])
                })
            })
        },
    )?;

    // 5. bool_and, bool_or, bool_and_not : Two -> Two -> Two
    let bool_and = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, b.two_zero(), y, x)
                })
            })
        },
    )?;

    let bool_or = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, y, b.two_one(), x)
                })
            })
        },
    )?;

    let bool_and_not = push_def(
        arena,
        declarations,
        |b| {
            let two = b.two();
            b.arrow(two, b.arrow(two, two))
        },
        |b| {
            let two = b.two();
            b.lam("x", two, |b| {
                b.lam("y", two, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let cm = b.lam("_", two, |_| two);
                    b.case_two(cm, x, b.two_zero(), y)
                })
            })
        },
    )?;

    // 6. nat_and, nat_or, nat_and_not : Nat -> Nat -> Nat
    let nat_and = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_and), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    let nat_or = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_or), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    let nat_and_not = push_def(
        arena,
        declarations,
        |b| {
            let n = b.c0(c.nat);
            b.arrow(n, b.arrow(n, n))
        },
        |b| {
            let n = b.c0(c.nat);
            b.lam("a", n, |b| {
                b.lam("y", n, |b| {
                    let a = b.var("a");
                    let y = b.var("y");
                    b.apps(
                        b.c0(nat_bit_op),
                        &[b.c0(bool_and_not), b.app2(c.nat_add, a, y), a, y],
                    )
                })
            })
        },
    )?;

    // 7. int_and : Int -> Int -> Int (two's-complement bitwise AND, agreeing with all fixed widths)
    //    int_and (NonNeg a)  (NonNeg y)  = NonNeg  (nat_and a y)
    //    int_and (NonNeg a)  (NegSucc y) = NonNeg  (nat_and_not a y)
    //    int_and (NegSucc a) (NonNeg y)  = NonNeg  (nat_and_not y a)
    //    int_and (NegSucc a) (NegSucc y) = NegSucc (nat_or a y)
    let int_and = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, i))
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let ma = b.lam("_", i, |_| i);
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and_not, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_and_not, nb, na1))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_or, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, x])
                })
            })
        },
    )?;

    // 8. int_or : Int -> Int -> Int (two's-complement bitwise OR, agreeing with all fixed widths)
    //    int_or (NonNeg a)  (NonNeg y)  = NonNeg  (nat_or a y)
    //    int_or (NonNeg a)  (NegSucc y) = NegSucc (nat_and_not y a)
    //    int_or (NegSucc a) (NonNeg y)  = NegSucc (nat_and_not a y)
    //    int_or (NegSucc a) (NegSucc y) = NegSucc (nat_and a y)
    let int_or = push_def(
        arena,
        declarations,
        |b| {
            let i = b.c0(c.int);
            b.arrow(i, b.arrow(i, i))
        },
        |b| {
            let i = b.c0(c.int);
            let n = b.c0(c.nat);
            let irec = b.c_level(c.int_rec, 0);
            b.lam("x", i, |b| {
                b.lam("y", i, |b| {
                    let x = b.var("x");
                    let y = b.var("y");
                    let ma = b.lam("_", i, |_| i);
                    let a_nn = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_nonneg, b.app2(nat_or, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and_not, nb, na1))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = b.lam("na", n, |b| {
                        let na = b.var("na");
                        let y1 = b.shift(y, 0, 1);
                        let mb = b.lam("_", i, |_| i);
                        let b_nn = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and_not, na1, nb))
                        });
                        let b_ns = b.lam("nb", n, |b| {
                            let na1 = b.shift(na, 0, 1);
                            let nb = b.var("nb");
                            b.app1(c.int_negsucc, b.app2(nat_and, na1, nb))
                        });
                        b.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    b.apps(irec, &[ma, a_nn, a_ns, x])
                })
            })
        },
    )?;

    Some(IntegerBitwiseOps {
        nat_lsb,
        nat_half,
        nat_bit_cons,
        nat_bit_op,
        bool_and,
        bool_or,
        bool_and_not,
        nat_and,
        nat_or,
        nat_and_not,
        int_and,
        int_or,
    })
}

mod binary_add_laws;
mod laws;

pub(super) use binary_add_laws::emit_binary_add_laws;
pub(super) use laws::emit_bitwise_laws;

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
    core: IntegerCore,
) -> Option<IntegerBitwiseOps> {
    // 1. nat_lsb : Nat -> Two
    //    nat_lsb 0 = 0
    //    nat_lsb (S n) = CaseTwo (nat_lsb n) [0 => 1, 1 => 0]
    let nat_lsb = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            builder.arrow(nat_type, two)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("_", nat_type, |_| two);
            let zero_bit = builder.two_zero();
            let succ_case = builder.lam("_k", nat_type, |builder| {
                builder.lam("ih", two, |builder| {
                    let ih = builder.var("ih");
                    let cm = builder.lam("_", two, |_| two);
                    builder.case_two(cm, builder.two_one(), builder.two_zero(), ih)
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(nrec, &[motive, zero_bit, succ_case, value_term])
            })
        },
    )?;

    // 2. nat_half : Nat -> Nat
    //    nat_half 0 = 0
    //    nat_half (S n) = CaseTwo (nat_lsb n) [0 => nat_half n, 1 => S (nat_half n)]
    let nat_half = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.arrow(nat_type, nat_type)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            let motive = builder.lam("_", nat_type, |_| nat_type);
            let zero_nat = builder.c0(core.nat_zero);
            let succ_case = builder.lam("k", nat_type, |builder| {
                builder.lam("ih", nat_type, |builder| {
                    let index_term = builder.var("k");
                    let ih = builder.var("ih");
                    let cm = builder.lam("_", two, |_| nat_type);
                    builder.case_two(
                        cm,
                        ih,
                        builder.app1(core.nat_succ, ih),
                        builder.app1(nat_lsb, index_term),
                    )
                })
            });
            builder.lam("x", nat_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(nrec, &[motive, zero_nat, succ_case, value_term])
            })
        },
    )?;

    // 3. nat_bit_cons : Two -> Nat -> Nat
    //    nat_bit_cons 0 q = nat_double q
    //    nat_bit_cons 1 q = S (nat_double q)
    let nat_bit_cons = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            let nn = builder.arrow(nat_type, nat_type);
            builder.arrow(two, nn)
        },
        |builder| {
            let two = builder.two();
            let nat_type = builder.c0(core.nat);
            builder.lam("bit", two, |builder| {
                builder.lam("q", nat_type, |builder| {
                    let bit = builder.var("bit");
                    let quotient_term = builder.var("q");
                    let dq = builder.app1(core.nat_double, quotient_term);
                    let cm = builder.lam("_", two, |_| nat_type);
                    builder.case_two(cm, dq, builder.app1(core.nat_succ, dq), bit)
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
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            let nn = builder.arrow(nat_type, nat_type);
            let nnn = builder.arrow(nat_type, nn);
            let nnnn = builder.arrow(nat_type, nnn);
            builder.arrow(op_ty, nnnn)
        },
        |builder| {
            let two = builder.two();
            let op_ty = builder.arrow(two, builder.arrow(two, two));
            let nat_type = builder.c0(core.nat);
            let nrec = builder.c_level(core.nat_rec, 0);
            let ih_ty = builder.arrow(nat_type, builder.arrow(nat_type, nat_type));
            builder.lam("op", op_ty, |builder| {
                builder.lam("fuel", nat_type, |builder| {
                    let fuel = builder.var("fuel");
                    let motive = builder.lam("_", nat_type, |_| ih_ty);
                    let zero_case = builder.lam("_a", nat_type, |builder| {
                        builder.lam("_y", nat_type, |builder| builder.c0(core.nat_zero))
                    });
                    let succ_case = builder.lam("_f", nat_type, |builder| {
                        builder.lam("ih", ih_ty, |builder| {
                            builder.lam("a", nat_type, |builder| {
                                builder.lam("y", nat_type, |builder| {
                                    let operation = builder.var("op");
                                    let ih = builder.var("ih");
                                    let left_term = builder.var("a");
                                    let right_term = builder.var("y");
                                    let bit = builder.apps(
                                        operation,
                                        &[
                                            builder.app1(nat_lsb, left_term),
                                            builder.app1(nat_lsb, right_term),
                                        ],
                                    );
                                    let high_result = builder.apps(
                                        ih,
                                        &[
                                            builder.app1(nat_half, left_term),
                                            builder.app1(nat_half, right_term),
                                        ],
                                    );
                                    builder.app2(nat_bit_cons, bit, high_result)
                                })
                            })
                        })
                    });
                    builder.apps(nrec, &[motive, zero_case, succ_case, fuel])
                })
            })
        },
    )?;

    // 5. bool_and, bool_or, bool_and_not : Two -> Two -> Two
    let bool_and = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            builder.arrow(two, builder.arrow(two, two))
        },
        |builder| {
            let two = builder.two();
            builder.lam("x", two, |builder| {
                builder.lam("y", two, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let cm = builder.lam("_", two, |_| two);
                    builder.case_two(cm, builder.two_zero(), right_term, value_term)
                })
            })
        },
    )?;

    let bool_or = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            builder.arrow(two, builder.arrow(two, two))
        },
        |builder| {
            let two = builder.two();
            builder.lam("x", two, |builder| {
                builder.lam("y", two, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let cm = builder.lam("_", two, |_| two);
                    builder.case_two(cm, right_term, builder.two_one(), value_term)
                })
            })
        },
    )?;

    let bool_and_not = push_def(
        arena,
        declarations,
        |builder| {
            let two = builder.two();
            builder.arrow(two, builder.arrow(two, two))
        },
        |builder| {
            let two = builder.two();
            builder.lam("x", two, |builder| {
                builder.lam("y", two, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let cm = builder.lam("_", two, |_| two);
                    builder.case_two(cm, value_term, builder.two_zero(), right_term)
                })
            })
        },
    )?;

    // 6. nat_and, nat_or, nat_and_not : Nat -> Nat -> Nat
    let nat_and = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.arrow(nat_type, builder.arrow(nat_type, nat_type))
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.apps(
                        builder.c0(nat_bit_op),
                        &[
                            builder.c0(bool_and),
                            builder.app2(core.nat_add, left_term, right_term),
                            left_term,
                            right_term,
                        ],
                    )
                })
            })
        },
    )?;

    let nat_or = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.arrow(nat_type, builder.arrow(nat_type, nat_type))
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.apps(
                        builder.c0(nat_bit_op),
                        &[
                            builder.c0(bool_or),
                            builder.app2(core.nat_add, left_term, right_term),
                            left_term,
                            right_term,
                        ],
                    )
                })
            })
        },
    )?;

    let nat_and_not = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.arrow(nat_type, builder.arrow(nat_type, nat_type))
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            builder.lam("a", nat_type, |builder| {
                builder.lam("y", nat_type, |builder| {
                    let left_term = builder.var("a");
                    let right_term = builder.var("y");
                    builder.apps(
                        builder.c0(nat_bit_op),
                        &[
                            builder.c0(bool_and_not),
                            builder.app2(core.nat_add, left_term, right_term),
                            left_term,
                            right_term,
                        ],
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(int_type, builder.arrow(int_type, int_type))
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let ma = builder.lam("_", int_type, |_| int_type);
                    let a_nn = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("_", int_type, |_| int_type);
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_nonneg, builder.app2(nat_and, na1, nb))
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_nonneg, builder.app2(nat_and_not, na1, nb))
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("_", int_type, |_| int_type);
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_nonneg, builder.app2(nat_and_not, nb, na1))
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_negsucc, builder.app2(nat_or, na1, nb))
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    builder.apps(irec, &[ma, a_nn, a_ns, value_term])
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
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(int_type, builder.arrow(int_type, int_type))
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("x", int_type, |builder| {
                builder.lam("y", int_type, |builder| {
                    let value_term = builder.var("x");
                    let right_term = builder.var("y");
                    let ma = builder.lam("_", int_type, |_| int_type);
                    let a_nn = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("_", int_type, |_| int_type);
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_nonneg, builder.app2(nat_or, na1, nb))
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_negsucc, builder.app2(nat_and_not, nb, na1))
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    let a_ns = builder.lam("na", nat_type, |builder| {
                        let na = builder.var("na");
                        let y1 = builder.shift(right_term, 0, 1);
                        let mb = builder.lam("_", int_type, |_| int_type);
                        let b_nn = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_negsucc, builder.app2(nat_and_not, na1, nb))
                        });
                        let b_ns = builder.lam("nb", nat_type, |builder| {
                            let na1 = builder.shift(na, 0, 1);
                            let nb = builder.var("nb");
                            builder.app1(core.int_negsucc, builder.app2(nat_and, na1, nb))
                        });
                        builder.apps(irec, &[mb, b_nn, b_ns, y1])
                    });
                    builder.apps(irec, &[ma, a_nn, a_ns, value_term])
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

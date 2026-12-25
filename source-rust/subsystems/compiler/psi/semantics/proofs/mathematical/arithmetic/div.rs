// Integer division, remainder, Euclidean wrap, and floor-division operations
// (`IntegerDivOps`) plus shared sign-discrimination and trichotomy helpers.
//
// `nat_rem` and `nat_div` are defined as structural rollover counters on the
// dividend `a` (increment `r`, reset to `0` and bump `q` whenever `S r == d`),
// avoiding subtraction or well-founded recursion in the kernel.
//
// `int_quot` and `int_rem` truncate toward zero so the remainder carries the
// dividend's sign and `int_quot a b * b + int_rem a b = a`. `int_wrap_range`
// and `int_floor_div` adjust negative remainders to Euclidean / floor semantics.
//
// Submodules:
//   - `laws.rs`: quotient/remainder identity, sign, bound, and multiple-of-divisor laws.
//   - `wrap_floor_laws.rs`: modular wrap-range and floor-division tight bound laws.

use super::*;

pub(super) fn emit_div_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    cmp: IntegerCompareOps,
) -> Option<IntegerDivOps> {
    // 1. nat_rem : Nat -> Nat -> Nat
    //    nat_rem 0 b = 0
    //    nat_rem (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => S (nat_rem a b), 1 => 0]
    let nat_rem = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nn = builder.arrow(nat_type, nat_type);
            builder.arrow(nat_type, nn)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("d", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let motive = builder.lam("_", nat_type, |_| nat_type);
                    let nat_zero_term = builder.c0(core.nat_zero);
                    let succ_case = builder.lam("_k", nat_type, |builder| {
                        builder.lam("ih", nat_type, |builder| {
                            let divisor = builder.var("d");
                            let ih = builder.var("ih");
                            let sih = builder.app1(core.nat_succ, ih);
                            let eq = builder.app2(cmp.nat_eq_bool, sih, divisor);
                            let cm = builder.lam("_", two, |_| nat_type);
                            builder.case_two(cm, sih, builder.c0(core.nat_zero), eq)
                        })
                    });
                    builder.apps(nrec, &[motive, nat_zero_term, succ_case, dividend])
                })
            })
        },
    )?;

    // 2. nat_div : Nat -> Nat -> Nat
    //    nat_div 0 b = 0
    //    nat_div (S a) b = CaseTwo (nat_eq_bool (S (nat_rem a b)) b) [0 => nat_div a b, 1 => S (nat_div a b)]
    let nat_div = push_def(
        arena,
        declarations,
        |builder| {
            let nat_type = builder.c0(core.nat);
            let nn = builder.arrow(nat_type, nat_type);
            builder.arrow(nat_type, nn)
        },
        |builder| {
            let nat_type = builder.c0(core.nat);
            let two = builder.two();
            let nrec = builder.c_level(core.nat_rec, 0);
            builder.lam("a", nat_type, |builder| {
                builder.lam("d", nat_type, |builder| {
                    let dividend = builder.var("a");
                    let motive = builder.lam("_", nat_type, |_| nat_type);
                    let nat_zero_term = builder.c0(core.nat_zero);
                    let succ_case = builder.lam("k", nat_type, |builder| {
                        builder.lam("ih", nat_type, |builder| {
                            let step_nat = builder.var("k");
                            let divisor = builder.var("d");
                            let ih = builder.var("ih");
                            let rk = builder.app2(nat_rem, step_nat, divisor);
                            let srk = builder.app1(core.nat_succ, rk);
                            let eq = builder.app2(cmp.nat_eq_bool, srk, divisor);
                            let cm = builder.lam("_", two, |_| nat_type);
                            builder.case_two(cm, ih, builder.app1(core.nat_succ, ih), eq)
                        })
                    });
                    builder.apps(nrec, &[motive, nat_zero_term, succ_case, dividend])
                })
            })
        },
    )?;

    // 3. int_abs_nat : Int -> Nat
    //    int_abs_nat (NonNeg k) = k
    //    int_abs_nat (NegSucc k) = S k
    let int_abs_nat = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            builder.arrow(int_type, nat_type)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            let motive = builder.lam("_", int_type, |_| nat_type);
            let nonneg = builder.lam("k", nat_type, |builder| builder.var("k"));
            let negsucc = builder.lam("k", nat_type, |builder| {
                builder.app1(core.nat_succ, builder.var("k"))
            });
            builder.lam("x", int_type, |builder| {
                let value_term = builder.var("x");
                builder.apps(irec, &[motive, nonneg, negsucc, value_term])
            })
        },
    )?;

    // 4. int_quot : Int -> Int -> Int (truncating toward zero)
    //    int_quot (NonNeg a) (NonNeg b) = NonNeg (nat_div a b)
    //    int_quot (NonNeg a) (NegSucc b) = int_neg (NonNeg (nat_div a (S b)))
    //    int_quot (NegSucc a) (NonNeg b) = int_neg (NonNeg (nat_div (S a) b))
    //    int_quot (NegSucc a) (NegSucc b) = NonNeg (nat_div (S a) (S b))
    let int_quot = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let ii = builder.arrow(int_type, int_type);
            builder.arrow(int_type, ii)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("d", int_type, |builder| {
                    let dividend = builder.var("a");
                    let motive_a = builder.lam("_", int_type, |_| int_type);
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let divisor = builder.var("d");
                        let motive_d = builder.lam("_", int_type, |_| int_type);
                        let d_nonneg = builder.lam("nd", nat_type, |builder| {
                            let quotient =
                                builder.app2(nat_div, builder.var("na"), builder.var("nd"));
                            builder.app1(core.int_nonneg, quotient)
                        });
                        let d_negsucc = builder.lam("nd", nat_type, |builder| {
                            let snd = builder.app1(core.nat_succ, builder.var("nd"));
                            let quotient = builder.app2(nat_div, builder.var("na"), snd);
                            let nq = builder.app1(core.int_nonneg, quotient);
                            builder.app1(core.int_neg, nq)
                        });
                        builder.apps(irec, &[motive_d, d_nonneg, d_negsucc, divisor])
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let divisor = builder.var("d");
                        let motive_d = builder.lam("_", int_type, |_| int_type);
                        let d_nonneg = builder.lam("nd", nat_type, |builder| {
                            let sna = builder.app1(core.nat_succ, builder.var("na"));
                            let quotient = builder.app2(nat_div, sna, builder.var("nd"));
                            let nq = builder.app1(core.int_nonneg, quotient);
                            builder.app1(core.int_neg, nq)
                        });
                        let d_negsucc = builder.lam("nd", nat_type, |builder| {
                            let sna = builder.app1(core.nat_succ, builder.var("na"));
                            let snd = builder.app1(core.nat_succ, builder.var("nd"));
                            let quotient = builder.app2(nat_div, sna, snd);
                            builder.app1(core.int_nonneg, quotient)
                        });
                        builder.apps(irec, &[motive_d, d_nonneg, d_negsucc, divisor])
                    });
                    builder.apps(irec, &[motive_a, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // 5. int_rem : Int -> Int -> Int (truncating toward zero, sign follows dividend)
    //    int_rem (NonNeg a) b = NonNeg (nat_rem a (int_abs_nat b))
    //    int_rem (NegSucc a) b = int_neg (NonNeg (nat_rem (S a) (int_abs_nat b)))
    let int_rem = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            let ii = builder.arrow(int_type, int_type);
            builder.arrow(int_type, ii)
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let nat_type = builder.c0(core.nat);
            let irec = builder.c_level(core.int_rec, 0);
            builder.lam("a", int_type, |builder| {
                builder.lam("d", int_type, |builder| {
                    let dividend = builder.var("a");
                    let motive = builder.lam("_", int_type, |_| int_type);
                    let a_nonneg = builder.lam("na", nat_type, |builder| {
                        let ad = builder.app1(int_abs_nat, builder.var("d"));
                        let remainder_term = builder.app2(nat_rem, builder.var("na"), ad);
                        builder.app1(core.int_nonneg, remainder_term)
                    });
                    let a_negsucc = builder.lam("na", nat_type, |builder| {
                        let sna = builder.app1(core.nat_succ, builder.var("na"));
                        let ad = builder.app1(int_abs_nat, builder.var("d"));
                        let remainder_term = builder.app2(nat_rem, sna, ad);
                        let nr = builder.app1(core.int_nonneg, remainder_term);
                        builder.app1(core.int_neg, nr)
                    });
                    builder.apps(irec, &[motive, a_nonneg, a_negsucc, dividend])
                })
            })
        },
    )?;

    // 6. int_euc_mod_adjust : Int -> Int -> Int
    //    int_euc_mod_adjust (NonNeg k) mv = NonNeg k
    //    int_euc_mod_adjust (NegSucc k) mv = int_add (NegSucc k) mv
    let int_euc_mod_adjust = push_def(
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
            builder.lam("r", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    let remainder_term = builder.var("r");
                    let motive = builder.lam("_", int_type, |_| int_type);
                    let nonneg = builder.lam("k", nat_type, |builder| {
                        builder.app1(core.int_nonneg, builder.var("k"))
                    });
                    let negsucc = builder.lam("k", nat_type, |builder| {
                        let nk = builder.app1(core.int_negsucc, builder.var("k"));
                        builder.app2(core.int_add, nk, builder.var("mv"))
                    });
                    builder.apps(irec, &[motive, nonneg, negsucc, remainder_term])
                })
            })
        },
    )?;

    // 7. int_wrap_range : Int -> Int -> Int -> Int
    //    int_wrap_range lo mv x = int_add lo (int_euc_mod_adjust (int_rem (int_sub x lo) mv) mv)
    let int_wrap_range = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(
                int_type,
                builder.arrow(int_type, builder.arrow(int_type, int_type)),
            )
        },
        |builder| {
            let int_type = builder.c0(core.int);
            builder.lam("lo", int_type, |builder| {
                builder.lam("mv", int_type, |builder| {
                    builder.lam("x", int_type, |builder| {
                        let low_bound = builder.var("lo");
                        let mv = builder.var("mv");
                        let value_term = builder.var("x");
                        let xm = builder.app2(core.int_sub, value_term, low_bound);
                        let remainder = builder.app2(int_rem, xm, mv);
                        builder.app2(
                            core.int_add,
                            low_bound,
                            builder.app2(int_euc_mod_adjust, remainder, mv),
                        )
                    })
                })
            })
        },
    )?;

    // 8. int_floor_div : Int -> Int -> Int
    //    int_floor_div x d = case_two (int_is_nonneg (int_rem x d)) (int_sub (int_quot x d) int_one) (int_quot x d)
    let int_floor_div = push_def(
        arena,
        declarations,
        |builder| {
            let int_type = builder.c0(core.int);
            builder.arrow(int_type, builder.arrow(int_type, int_type))
        },
        |builder| {
            let int_type = builder.c0(core.int);
            let two = builder.two();
            builder.lam("x", int_type, |builder| {
                builder.lam("d", int_type, |builder| {
                    let value_term = builder.var("x");
                    let divisor = builder.var("d");
                    let quotient = builder.app2(int_quot, value_term, divisor);
                    let remainder_term = builder.app2(int_rem, value_term, divisor);
                    let one = builder.c0(core.int_one);
                    let qm1 = builder.app2(core.int_sub, quotient, one);
                    let scrut = builder.app1(cmp.int_is_nonneg, remainder_term);
                    let motive = builder.lam("_", two, |_| int_type);
                    builder.case_two(motive, qm1, quotient, scrut)
                })
            })
        },
    )?;

    Some(IntegerDivOps {
        nat_rem,
        nat_div,
        int_abs_nat,
        int_quot,
        int_rem,
        int_euc_mod_adjust,
        int_wrap_range,
        int_floor_div,
    })
}

/// Build `Empty` from `eq : Id Int (NonNeg a) (NegSucc b)`.
fn nonneg_ne_negsucc(
    builder: &Builder<'_>,
    core: IntegerCore,
    nonneg_nat: TermHandle,
    neg_b: TermHandle,
    eq: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nat_type = builder.c0(core.nat);
    let irec1 = builder.c_level(core.int_rec, 1);
    let empty = builder.empty();
    let box_empty = builder.boxed(empty);
    let is_nonneg_prop = builder.lam("z", int_type, |builder| {
        let third_term = builder.var("z");
        let motive = builder.lam("_", int_type, |builder| builder.type_n(0));
        let ok = builder.lam("_", nat_type, |builder| builder.two());
        let bad = builder.lam("_", nat_type, |_| box_empty);
        builder.apps(irec1, &[motive, ok, bad, third_term])
    });
    let na = builder.app1(core.int_nonneg, nonneg_nat);
    let nb = builder.app1(core.int_negsucc, neg_b);
    let boxed_absurd = builder.transport(int_type, is_nonneg_prop, na, nb, eq, builder.two_zero());
    let box_motive = builder.lam("_bx", box_empty, |_| empty);
    let box_body = builder.lam("_e", empty, |builder| builder.var("_e"));
    builder.box_elim(box_motive, box_body, boxed_absurd)
}

/// Build `Empty` from `h : int_le int_zero (NegSucc k)`.
fn zero_le_negsucc_absurd(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
    nonneg_proof: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let int_zero_term = builder.c0(core.int_zero);
    let witness = builder.fst(nonneg_proof);
    let eq = builder.snd(nonneg_proof);
    let nw = builder.app1(core.int_nonneg, witness);
    let add_zw = builder.app2(core.int_add, int_zero_term, nw);
    let nk = builder.app1(core.int_negsucc, magnitude_nat);
    let e1 = builder.sym(
        int_type,
        add_zw,
        nw,
        builder.app1(order_laws.int_add_zero_left, nw),
    );
    let nw_eq_nk = builder.trans(int_type, nw, add_zw, nk, e1, eq);
    nonneg_ne_negsucc(builder, core, witness, magnitude_nat, nw_eq_nk)
}

/// Build `int_le int_zero (NonNeg k)`.
fn zero_le_nonneg(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
) -> TermHandle {
    let int_zero_term = builder.c0(core.int_zero);
    let nk = builder.app1(core.int_nonneg, magnitude_nat);
    let eq = builder.app1(order_laws.int_add_zero_left, nk);
    builder.ascribe(
        builder.app2(core.int_le, int_zero_term, nk),
        builder.pair(magnitude_nat, eq),
    )
}

/// Build `int_le (int_neg (NonNeg k)) int_zero`.
fn neg_nonneg_le_zero(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    magnitude_nat: TermHandle,
) -> TermHandle {
    let int_zero_term = builder.c0(core.int_zero);
    let nk = builder.app1(core.int_nonneg, magnitude_nat);
    let neg_nk = builder.app1(core.int_neg, nk);
    let eq = builder.app1(order_laws.int_add_neg_left, nk);
    builder.ascribe(
        builder.app2(core.int_le, neg_nk, int_zero_term),
        builder.pair(magnitude_nat, eq),
    )
}

/// Build `int_le (int_neg y) (int_neg x)` from `h : int_le x y`.
fn int_neg_le_antitone(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    order_proof: TermHandle,
) -> TermHandle {
    let int_zero_term = builder.c0(core.int_zero);
    let sub_y = builder.app2(core.int_sub, int_zero_term, right_term);
    let sub_x = builder.app2(core.int_sub, int_zero_term, left_term);
    let ny = builder.app1(core.int_neg, right_term);
    let nx = builder.app1(core.int_neg, left_term);
    let raw = builder.apps(
        builder.c0(order_laws.int_sub_le_antitone),
        &[int_zero_term, left_term, right_term, order_proof],
    );
    let s1 = builder.apps(
        builder.c0(order_laws.int_le_subst_left),
        &[
            sub_y,
            ny,
            sub_x,
            builder.app1(order_laws.int_add_zero_left, ny),
            raw,
        ],
    );
    builder.apps(
        builder.c0(order_laws.int_le_subst_right),
        &[
            ny,
            sub_x,
            nx,
            builder.app1(order_laws.int_add_zero_left, nx),
            s1,
        ],
    )
}

/// Build `Id Int (int_mul (int_neg x) y) (int_neg (int_mul x y))`.
fn int_mul_neg_left(
    builder: &Builder<'_>,
    core: IntegerCore,
    mul_laws: IntegerMulLaws,
    left_term: TermHandle,
    right_term: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nx = builder.app1(core.int_neg, left_term);
    let lhs = builder.app2(core.int_mul, nx, right_term);
    let s1 = builder.app2(core.int_mul, right_term, nx);
    let s2 = builder.app1(
        core.int_neg,
        builder.app2(core.int_mul, right_term, left_term),
    );
    let rhs = builder.app1(
        core.int_neg,
        builder.app2(core.int_mul, left_term, right_term),
    );
    let e1 = builder.app2(mul_laws.int_mul_comm, nx, right_term);
    let e2 = builder.app2(mul_laws.int_mul_neg_right, right_term, left_term);
    let e3 = builder.cong(
        int_type,
        int_type,
        builder.c0(core.int_neg),
        builder.app2(core.int_mul, right_term, left_term),
        builder.app2(core.int_mul, left_term, right_term),
        builder.app2(mul_laws.int_mul_comm, right_term, left_term),
    );
    builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
}

/// Build `Id Int (int_add (int_mul (NonNeg (nat_div na nb)) (NonNeg nb)) (NonNeg (nat_rem na nb))) (NonNeg na)`.
fn nonneg_div_rem_int(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    div_ops: IntegerDivOps,
    nat_div_rem_spec: u32,
    na: TermHandle,
    nb: TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nat_type = builder.c0(core.nat);
    let quotient = builder.app2(div_ops.nat_div, na, nb);
    let remainder_term = builder.app2(div_ops.nat_rem, na, nb);
    let nq = builder.app1(core.int_nonneg, quotient);
    let nnb = builder.app1(core.int_nonneg, nb);
    let nr = builder.app1(core.int_nonneg, remainder_term);
    let mul_i = builder.app2(core.int_mul, nq, nnb);
    let mul_n = builder.app2(core.nat_mul, quotient, nb);
    let nmul = builder.app1(core.int_nonneg, mul_n);
    let lhs = builder.app2(core.int_add, mul_i, nr);
    let s1 = builder.app2(core.int_add, nmul, nr);
    let s2 = builder.app1(
        core.int_nonneg,
        builder.app2(core.nat_add, mul_n, remainder_term),
    );
    let rhs = builder.app1(core.int_nonneg, na);
    let add_nr = builder.lam("_x", int_type, |builder| {
        builder.app2(core.int_add, builder.var("_x"), builder.shift(nr, 0, 1))
    });
    let e1 = builder.cong(
        int_type,
        int_type,
        add_nr,
        mul_i,
        nmul,
        builder.app2(mul_laws.int_mul_nonneg_nat, quotient, nb),
    );
    let e2 = builder.app2(order_laws.int_add_nonneg_add, mul_n, remainder_term);
    let e3 = builder.cong(
        nat_type,
        int_type,
        builder.c0(core.int_nonneg),
        builder.app2(core.nat_add, mul_n, remainder_term),
        na,
        builder.app2(nat_div_rem_spec, na, nb),
    );
    builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (rhs, e3)])
}

/// Build `int_le x y` from `not_lt : int_lt y x -> Empty`, by casing on `int_sub y x`.
pub(super) fn int_le_or_lt_elim(
    builder: &Builder<'_>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    left_term: TermHandle,
    right_term: TermHandle,
    target: TermHandle,
    on_le: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
    on_lt: impl FnOnce(&Builder<'_>, TermHandle) -> TermHandle,
) -> TermHandle {
    let int_type = builder.c0(core.int);
    let nat_type = builder.c0(core.nat);
    let irec = builder.c_level(core.int_rec, 0);
    let diff = builder.app2(core.int_sub, right_term, left_term);
    let motive = builder.lam("_d", int_type, |builder| {
        let divisor = builder.var("_d");
        let eq_ty = builder.id(int_type, builder.shift(diff, 0, 1), divisor);
        builder.arrow(eq_ty, builder.shift(target, 0, 1))
    });
    let nonneg_case = builder.lam("_k", nat_type, |builder| {
        let step_nat = builder.var("_k");
        let nk = builder.app1(core.int_nonneg, step_nat);
        let diff1 = builder.shift(diff, 0, 1);
        let eq_ty = builder.id(int_type, diff1, nk);
        builder.lam("_heq", eq_ty, |builder| {
            let step_nat = builder.var("_k");
            let heq = builder.var("_heq");
            let x2 = builder.shift(left_term, 0, 2);
            let y2 = builder.shift(right_term, 0, 2);
            let diff2 = builder.shift(diff, 0, 2);
            let nk = builder.app1(core.int_nonneg, step_nat);
            // int_add x (NonNeg k) = int_add x (y - x) = int_add (y - x) x = y
            let lhs = builder.app2(core.int_add, x2, nk);
            let s1 = builder.app2(core.int_add, x2, diff2);
            let s2 = builder.app2(core.int_add, diff2, x2);
            let add_x = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.shift(x2, 0, 1), builder.var("_z"))
            });
            let e1 = builder.cong(
                int_type,
                int_type,
                add_x,
                nk,
                diff2,
                builder.sym(int_type, diff2, nk, heq),
            );
            let e2 = builder.app2(order_laws.int_add_comm, x2, diff2);
            let e3 = builder.app2(order_laws.int_add_cancel_sub, y2, x2);
            let eq = builder.trans_chain(int_type, lhs, &[(s1, e1), (s2, e2), (y2, e3)]);
            let h_le = builder.ascribe(
                builder.app2(core.int_le, x2, y2),
                builder.pair(step_nat, eq),
            );
            on_le(builder, h_le)
        })
    });
    let negsucc_case = builder.lam("_k", nat_type, |builder| {
        let step_nat = builder.var("_k");
        let nk = builder.app1(core.int_negsucc, step_nat);
        let diff1 = builder.shift(diff, 0, 1);
        let eq_ty = builder.id(int_type, diff1, nk);
        builder.lam("_heq", eq_ty, |builder| {
            let step_nat = builder.var("_k");
            let heq = builder.var("_heq");
            let x2 = builder.shift(left_term, 0, 2);
            let y2 = builder.shift(right_term, 0, 2);
            let diff2 = builder.shift(diff, 0, 2);
            let one = builder.c0(core.int_one);
            let sk = builder.app1(core.nat_succ, step_nat);
            let nsk = builder.app1(core.int_nonneg, sk);
            let nk = builder.app1(core.int_negsucc, step_nat);
            let y1 = builder.app2(core.int_add, y2, one);
            let lhs = builder.app2(core.int_add, y1, builder.app1(core.int_nonneg, step_nat));
            // (y + 1) + NonNeg k = y + (1 + NonNeg k) = y + NonNeg (Succ k)
            let s1 = builder.app2(
                core.int_add,
                y2,
                builder.app2(core.int_add, one, builder.app1(core.int_nonneg, step_nat)),
            );
            let s2 = builder.app2(core.int_add, y2, nsk);
            // nsk = int_neg (NegSucc k) = int_neg (y - x) = int_neg (y + (-x)) = (-y) + (--x) = (-y) + x
            let neg_diff = builder.app1(core.int_neg, diff2);
            let s3 = builder.app2(core.int_add, y2, neg_diff);
            let neg_y = builder.app1(core.int_neg, y2);
            let neg_x = builder.app1(core.int_neg, x2);
            let neg_neg_x = builder.app1(core.int_neg, neg_x);
            let s4 = builder.app2(
                core.int_add,
                y2,
                builder.app2(core.int_add, neg_y, neg_neg_x),
            );
            let s5 = builder.app2(core.int_add, y2, builder.app2(core.int_add, neg_y, x2));
            let s6 = builder.app2(core.int_add, builder.app2(core.int_add, y2, neg_y), x2);
            let s7 = builder.app2(core.int_add, builder.c0(core.int_zero), x2);
            let add_y = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.shift(y2, 0, 1), builder.var("_z"))
            });
            let add_ny = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.shift(neg_y, 0, 1), builder.var("_z"))
            });
            let add_x_r = builder.lam("_z", int_type, |builder| {
                builder.app2(core.int_add, builder.var("_z"), builder.shift(x2, 0, 1))
            });
            let e1 = builder.apps(
                builder.c0(order_laws.int_add_assoc),
                &[y2, one, builder.app1(core.int_nonneg, step_nat)],
            );
            let one_plus_k = builder.app2(
                order_laws.int_add_nonneg_add,
                builder.app1(core.nat_succ, builder.c0(core.nat_zero)),
                step_nat,
            );
            let e2 = builder.cong(
                int_type,
                int_type,
                add_y,
                builder.app2(core.int_add, one, builder.app1(core.int_nonneg, step_nat)),
                nsk,
                one_plus_k,
            );
            // int_neg (NegSucc k) is definitionally NonNeg (Succ k)
            let nsk_eq_neg_diff = builder.cong(
                int_type,
                int_type,
                builder.c0(core.int_neg),
                nk,
                diff2,
                builder.sym(int_type, diff2, nk, heq),
            );
            let e3 = builder.cong(int_type, int_type, add_y, nsk, neg_diff, nsk_eq_neg_diff);
            let e4 = builder.cong(
                int_type,
                int_type,
                add_y,
                neg_diff,
                builder.app2(core.int_add, neg_y, neg_neg_x),
                builder.app2(order_laws.int_neg_add, y2, neg_x),
            );
            let e5 = builder.cong(
                int_type,
                int_type,
                add_y,
                builder.app2(core.int_add, neg_y, neg_neg_x),
                builder.app2(core.int_add, neg_y, x2),
                builder.cong(
                    int_type,
                    int_type,
                    add_ny,
                    neg_neg_x,
                    x2,
                    builder.app1(order_laws.int_neg_neg, x2),
                ),
            );
            let e6 = builder.sym(
                int_type,
                s6,
                s5,
                builder.apps(builder.c0(order_laws.int_add_assoc), &[y2, neg_y, x2]),
            );
            let e7 = builder.cong(
                int_type,
                int_type,
                add_x_r,
                builder.app2(core.int_add, y2, neg_y),
                builder.c0(core.int_zero),
                builder.app1(order_laws.int_add_neg_right, y2),
            );
            let e8 = builder.app1(order_laws.int_add_zero_left, x2);
            let eq = builder.trans_chain(
                int_type,
                lhs,
                &[
                    (s1, e1),
                    (s2, e2),
                    (s3, e3),
                    (s4, e4),
                    (s5, e5),
                    (s6, e6),
                    (s7, e7),
                    (x2, e8),
                ],
            );
            let h_lt = builder.ascribe(
                builder.app2(core.int_lt, y2, x2),
                builder.pair(step_nat, eq),
            );
            on_lt(builder, h_lt)
        })
    });
    let fn_term = builder.apps(irec, &[motive, nonneg_case, negsucc_case, diff]);
    builder.apps(fn_term, &[builder.refl(int_type, diff)])
}

mod laws;
mod wrap_floor_laws;

pub(super) use laws::emit_div_laws;
pub(super) use wrap_floor_laws::{emit_floor_div_laws, emit_wrap_laws};

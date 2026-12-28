// Emits `Nat` bit decomposition/reconstruction roundtrips, `Nat` order helpers,
// and fuel-independence/unfolding lemmas for `nat_bit_op` (`NatBitLemmas`).

use super::*;

pub(super) struct NatBitLemmas {
    pub(super) int_nonneg_inj: u32,
    pub(super) nat_reconstruct: u32, // `nat_bit_cons (nat_lsb n) (nat_half n) = n`.
    pub(super) nat_le_succ_mono: u32,
    pub(super) nat_le_succ_self: u32,
    pub(super) nat_le_pred_of_succ: u32,
    pub(super) nat_half_le_pred: u32, // `nat_half (S k) <= k`, establishing strict decrease for fuel proofs.
    pub(super) nat_eq_zero_of_le_zero: u32,
    pub(super) nat_le_add_left: u32,
    pub(super) nat_le_add_right: u32,
    pub(super) nat_bit_op_unfold: u32, // One-step fuel-independent unfolding of `nat_bit_op` on `(a, y)`.
    pub(super) nat_bit_op_step_cons: u32, // `nat_bit_op` on `nat_bit_cons b1 a` and `nat_bit_cons b2 y`.
}

pub(super) fn emit_nat_bit_lemmas(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    bitwise_ops: IntegerBitwiseOps,
) -> Option<NatBitLemmas> {
    // 0. int_nonneg_inj : Π(a y : Nat). Id Int (NonNeg a) (NonNeg y) -> Id Nat a y
    let int_nonneg_inj = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (pi [a: nat_type, y: nat_type]
            (arrow (id int_type, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y))),
                (id nat_type, (var a), (var y))))
        := {
            let proj = (lam [x: int_type]
                (apply irec, (lam [_: int_type] nat_type), (lam [k: nat_type] (var k)),
                    (lam [_k: nat_type] (decl core.nat_zero)), (var x)));
            (lam [
                a: nat_type,
                y: nat_type,
                h: (id int_type, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y))),
            ]
                (cong int_type, nat_type, proj, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y)), (var h)))
        }
    }?;

    // 1. nat_lsb_double : Π(a : Nat). Id Two (nat_lsb (nat_double a)) 0
    let nat_lsb_double = define_term! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: (decl core.nat)]
            (id two, (call bitwise_ops.nat_lsb, (call core.nat_double, (var a))), (two_zero)))
        := {
            let motive = (lam [a: nat_type]
                (id two, (call bitwise_ops.nat_lsb, (call core.nat_double, (var a))), (two_zero)));
            let zero_bit = (refl two, (two_zero));
            let flip2 = (lam [t: two] {
                let cm = (lam [_: two] two);
                (case_two cm, (two_one), (two_zero), (case_two cm, (two_one), (two_zero), (var t)))
            });
            let succ_case = (lam [
                k: nat_type,
                ih: (id two, (call bitwise_ops.nat_lsb, (call core.nat_double, (var k))), (two_zero)),
            ]
                (cong two, two, flip2, (call bitwise_ops.nat_lsb, (call core.nat_double, (var k))), (two_zero), (var ih)));
            (lam [a: nat_type] (apply nrec, motive, zero_bit, succ_case, (var a)))
        }
    }?;

    // 2. nat_lsb_succ_double : Π(a : Nat). Id Two (nat_lsb (S (nat_double a))) 1
    let nat_lsb_succ_double = define_term! { arena, declarations,
        let two = (two);
        (pi [a: (decl core.nat)]
            (id two, (call bitwise_ops.nat_lsb, (call core.nat_succ, (call core.nat_double, (var a)))), (two_one)))
        := {
            let flip = (lam [t: two] (case_two (lam [_: two] two), (two_one), (two_zero), (var t)));
            (lam [a: (decl core.nat)]
                (cong two, two, flip, (call bitwise_ops.nat_lsb, (call core.nat_double, (var a))), (two_zero),
                    (call nat_lsb_double, (var a))))
        }
    }?;

    // 3. nat_half_double : Π(a : Nat). Id Nat (nat_half (nat_double a)) a
    let nat_half_double = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type] (id nat_type, (call bitwise_ops.nat_half, (call core.nat_double, (var a))), (var a)))
        := {
            let motive = (lam [a: nat_type]
                (id nat_type, (call bitwise_ops.nat_half, (call core.nat_double, (var a))), (var a)));
            let zero_proof = (refl nat_type, (decl core.nat_zero));
            let succ_case = (lam [
                k: nat_type,
                ih: (id nat_type, (call bitwise_ops.nat_half, (call core.nat_double, (var k))), (var k)),
            ] {
                let dk = (call core.nat_double, (var k));
                let sdk = (call core.nat_succ, dk);
                let hdk = (call bitwise_ops.nat_half, dk);
                let hsdk = (call bitwise_ops.nat_half, sdk);
                let f_outer = (lam [t: two] {
                    let hsdk1 = (shift hsdk, 0, 1);
                    (case_two (lam [_: two] nat_type), hsdk1, (call core.nat_succ, hsdk1), (var t))
                });
                let f_inner = (lam [t: two] {
                    let hdk1 = (shift hdk, 0, 1);
                    (case_two (lam [_: two] nat_type), hdk1, (call core.nat_succ, hdk1), (var t))
                });
                let e2 = (cong nat_type, nat_type, (decl core.nat_succ), hsdk, hdk,
                    (cong two, nat_type, f_inner, (call bitwise_ops.nat_lsb, dk), (two_zero), (call nat_lsb_double, (var k))));
                (trans_chain nat_type, (call bitwise_ops.nat_half, (call core.nat_succ, sdk)),
                    [(call core.nat_succ, hsdk), (cong two, nat_type, f_outer, (call bitwise_ops.nat_lsb, sdk), (two_one), (call nat_lsb_succ_double, (var k)))],
                    [(call core.nat_succ, hdk), e2],
                    [(call core.nat_succ, (var k)), (cong nat_type, nat_type, (decl core.nat_succ), hdk, (var k), (var ih))])
            });
            (lam [a: nat_type] (apply nrec, motive, zero_proof, succ_case, (var a)))
        }
    }?;

    // 4. nat_half_succ_double : Π(a : Nat). Id Nat (nat_half (S (nat_double a))) a
    let nat_half_succ_double = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        [a: nat_type]
        => (id nat_type, (call bitwise_ops.nat_half, (call core.nat_succ, (call core.nat_double, (var a)))), (var a))
        := {
            let dk = (call core.nat_double, (var a));
            let hdk = (call bitwise_ops.nat_half, dk);
            let f_in = (lam [t: two] {
                let hdk1 = (shift hdk, 0, 1);
                (case_two (lam [_: two] nat_type), hdk1, (call core.nat_succ, hdk1), (var t))
            });
            (trans nat_type, (call bitwise_ops.nat_half, (call core.nat_succ, dk)), hdk, (var a),
                (cong two, nat_type, f_in, (call bitwise_ops.nat_lsb, dk), (two_zero), (call nat_lsb_double, (var a))),
                (call nat_half_double, (var a)))
        }
    }?;

    // 5. nat_lsb_bit_cons : Π(bit : Two) (q : Nat). Id Two (nat_lsb (nat_bit_cons bit q)) bit
    let nat_lsb_bit_cons = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        [bit: two, q: nat_type]
        => (id two, (call bitwise_ops.nat_lsb, (call bitwise_ops.nat_bit_cons, (var bit), (var q))), (var bit))
        := {
            let quotient_term = (var q);
            let cm = (lam [t: two]
                (id two, (call bitwise_ops.nat_lsb, (call bitwise_ops.nat_bit_cons, (var t), (shift quotient_term, 0, 1))),
                    (var t)));
            (case_two cm, (call nat_lsb_double, quotient_term), (call nat_lsb_succ_double, quotient_term), (var bit))
        }
    }?;

    // 6. nat_half_bit_cons : Π(bit : Two) (q : Nat). Id Nat (nat_half (nat_bit_cons bit q)) q
    let nat_half_bit_cons = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        (pi [bit: (two), q: nat_type]
            (id nat_type, (call bitwise_ops.nat_half, (call bitwise_ops.nat_bit_cons, (var bit), (var q))), (var q)))
        := (lam [bit: two, q: nat_type] {
            let quotient_term = (var q);
            let cm = (lam [t: two] {
                let q1 = (shift quotient_term, 0, 1);
                (id nat_type, (call bitwise_ops.nat_half, (call bitwise_ops.nat_bit_cons, (var t), q1)), q1)
            });
            (case_two cm, (call nat_half_double, quotient_term), (call nat_half_succ_double, quotient_term), (var bit))
        })
    }?;

    // 7. nat_reconstruct : Π(a : Nat). Id Nat (nat_bit_cons (nat_lsb a) (nat_half a)) a
    let nat_reconstruct = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type]
            (id nat_type,
                (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_half, (var a))),
                (var a)))
        := {
            let motive = (lam [a: nat_type]
                (id nat_type,
                    (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_half, (var a))),
                    (var a)));
            let zero_proof = (refl nat_type, (decl core.nat_zero));
            let succ_case = (lam [k: nat_type] {
                let induction_hypothesis_type = (id nat_type,
                    (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, (var k)), (call bitwise_ops.nat_half, (var k))),
                    (var k));
                (lam [ih: induction_hypothesis_type] {
                    let index_term = (var k);
                    let induction_hypothesis = (var ih);
                    let lk = (call bitwise_ops.nat_lsb, index_term);
                    let cm = (lam [t: two] {
                        let k1 = (shift index_term, 0, 1);
                        let sk1 = (call core.nat_succ, k1);
                        (arrow (id two, (call bitwise_ops.nat_lsb, k1), (var t)),
                            (id nat_type, (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, sk1), (call bitwise_ops.nat_half, sk1)),
                                sk1))
                    });
                    let b0 = (lam [p: (id two, lk, (two_zero))] {
                        let k1 = (shift index_term, 0, 1);
                        let natural_lsb_application_1 = (call bitwise_ops.nat_lsb, k1);
                        let natural_half_application_1 = (call bitwise_ops.nat_half, k1);
                        let sk1 = (call core.nat_succ, k1);
                        let f_lhs = (lam [t: two] {
                            let hk2 = (shift natural_half_application_1, 0, 1);
                            (call bitwise_ops.nat_bit_cons, (case_two (lam [_: two] two), (two_one), (two_zero), (var t)),
                                (case_two (lam [_: two] nat_type), hk2, (call core.nat_succ, hk2), (var t)))
                        });
                        let e2 = (cong two, nat_type,
                            (lam [t: two]
                                (call core.nat_succ, (call bitwise_ops.nat_bit_cons, (var t), (shift natural_half_application_1, 0, 1)))),
                            (two_zero), natural_lsb_application_1, (sym two, natural_lsb_application_1, (two_zero), (var p)));
                        (trans_chain nat_type,
                            (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, sk1), (call bitwise_ops.nat_half, sk1)),
                            [(call core.nat_succ, (call core.nat_double, natural_half_application_1)), (cong two, nat_type, f_lhs, natural_lsb_application_1, (two_zero), (var p))],
                            [(call core.nat_succ, (call bitwise_ops.nat_bit_cons, natural_lsb_application_1, natural_half_application_1)), e2],
                            [sk1, (cong nat_type, nat_type, (decl core.nat_succ), (call bitwise_ops.nat_bit_cons, natural_lsb_application_1, natural_half_application_1), k1, (shift induction_hypothesis, 0, 1))])
                    });
                    let b1 = (lam [p: (id two, lk, (two_one))] {
                        let k1 = (shift index_term, 0, 1);
                        let natural_lsb_application_1 = (call bitwise_ops.nat_lsb, k1);
                        let natural_half_application_1 = (call bitwise_ops.nat_half, k1);
                        let sk1 = (call core.nat_succ, k1);
                        let f_lhs = (lam [t: two] {
                            let hk2 = (shift natural_half_application_1, 0, 1);
                            (call bitwise_ops.nat_bit_cons, (case_two (lam [_: two] two), (two_one), (two_zero), (var t)),
                                (case_two (lam [_: two] nat_type), hk2, (call core.nat_succ, hk2), (var t)))
                        });
                        let e2 = (cong two, nat_type,
                            (lam [t: two]
                                (call core.nat_succ, (call bitwise_ops.nat_bit_cons, (var t), (shift natural_half_application_1, 0, 1)))),
                            (two_one), natural_lsb_application_1, (sym two, natural_lsb_application_1, (two_one), (var p)));
                        (trans_chain nat_type,
                            (call bitwise_ops.nat_bit_cons, (call bitwise_ops.nat_lsb, sk1), (call bitwise_ops.nat_half, sk1)),
                            [(call core.nat_succ, (call core.nat_succ, (call core.nat_double, natural_half_application_1))), (cong two, nat_type, f_lhs, natural_lsb_application_1, (two_one), (var p))],
                            [(call core.nat_succ, (call bitwise_ops.nat_bit_cons, natural_lsb_application_1, natural_half_application_1)), e2],
                            [sk1, (cong nat_type, nat_type, (decl core.nat_succ), (call bitwise_ops.nat_bit_cons, natural_lsb_application_1, natural_half_application_1), k1, (shift induction_hypothesis, 0, 1))])
                    });
                    (apply (case_two cm, b0, b1, lk), (refl two, lk))
                })
            });
            (lam [a: nat_type] (apply nrec, motive, zero_proof, succ_case, (var a)))
        }
    }?;

    // 8. nat_le_succ_mono : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg (S a)) (NonNeg (S y))
    //    and nat_le_step : Π(a y : Nat). int_le (NonNeg a) (NonNeg y) -> int_le (NonNeg a) (NonNeg (S y))
    let nat_le_succ_mono = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [
            a: nat_type,
            y: nat_type,
            h: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y))),
        ]
        => (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))),
            (call core.int_nonneg, (call core.nat_succ, (var y))))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let sna = (call core.int_nonneg, (call core.nat_succ, (var a)));
            let sny = (call core.int_nonneg, (call core.nat_succ, (var y)));
            let one = (decl core.int_one);
            let step1 = (call order_laws.int_le_subst_left, (call core.int_add, na, one), sna, (call core.int_add, ny, one),
                (trans int_type, (call core.int_add, na, one),
                    (call core.int_succ, (call core.int_add, na, (decl core.int_zero))), sna,
                    (call order_laws.int_add_succ_right, na, (decl core.int_zero)),
                    (cong int_type, int_type, (decl core.int_succ), (call core.int_add, na, (decl core.int_zero)), na,
                        (call order_laws.int_add_zero_right, na))),
                (call order_laws.int_add_monotone, na, ny, one, (var h)));
            (call order_laws.int_le_subst_right, sna, (call core.int_add, ny, one), sny,
                (trans int_type, (call core.int_add, ny, one),
                    (call core.int_succ, (call core.int_add, ny, (decl core.int_zero))), sny,
                    (call order_laws.int_add_succ_right, ny, (decl core.int_zero)),
                    (cong int_type, int_type, (decl core.int_succ), (call core.int_add, ny, (decl core.int_zero)), ny,
                        (call order_laws.int_add_zero_right, ny))),
                step1)
        }
    }?;

    // 9. nat_le_succ_self : Π(a : Nat). int_le (NonNeg a) (NonNeg (S a))
    let nat_le_succ_self = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: (decl core.nat)]
        => (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var a))))
        := {
            let sna = (call core.int_nonneg, (call core.nat_succ, (var a)));
            (ascribe (call core.int_le, (call core.int_nonneg, (var a)), sna),
                (pair (call core.nat_succ, (decl core.nat_zero)), (refl int_type, sna)))
        }
    }?;

    // 10. nat_le_pred_of_succ : Π(a y : Nat). int_le (NonNeg (S a)) (NonNeg (S y)) -> int_le (NonNeg a) (NonNeg y)
    let nat_le_pred_of_succ = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [
            a: nat_type,
            y: nat_type,
            h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var a))),
                (call core.int_nonneg, (call core.nat_succ, (var y)))),
        ]
        => (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var y)))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let sny = (call core.int_nonneg, (call core.nat_succ, (var y)));
            let witness = (fst (var h));
            let nk = (call core.int_nonneg, witness);
            let lhs = (call core.int_add, (call core.int_nonneg, (call core.nat_succ, (var a))), nk);
            let mid = (call core.int_succ, (call core.int_add, na, nk));
            let e_pred = (cong int_type, int_type, (decl core.int_pred), mid, sny,
                (trans int_type, mid, lhs, sny, (sym int_type, lhs, mid, (call order_laws.int_add_succ_left, na, nk)),
                    (snd (var h))));
            (ascribe (call core.int_le, na, ny),
                (pair witness,
                    (trans int_type, (call core.int_add, na, nk), (call core.int_pred, mid), ny,
                        (sym int_type, (call core.int_pred, mid), (call core.int_add, na, nk),
                            (call order_laws.int_pred_succ, (call core.int_add, na, nk))),
                        e_pred)))
        }
    }?;

    // 11. nat_half_succ_le : Π(a : Nat). int_le (NonNeg (nat_half (S a))) (NonNeg a)
    let nat_half_succ_le = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: (decl core.nat)]
            (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (call core.nat_succ, (var a)))),
                (call core.int_nonneg, (var a))))
        := {
            let motive = (lam [a: nat_type]
                (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (call core.nat_succ, (var a)))),
                    (call core.int_nonneg, (var a))));
            let zero_proof = (call order_laws.int_le_refl, (decl core.int_zero));
            let succ_case = (lam [k: nat_type] {
                let induction_hypothesis_type = (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (call core.nat_succ, (var k)))),
                    (call core.int_nonneg, (var k)));
                (lam [ih: induction_hypothesis_type] {
                    let sk = (call core.nat_succ, (var k));
                    let hsk = (call bitwise_ops.nat_half, sk);
                    let cm = (lam [t: two] {
                        let hsk1 = (shift hsk, 0, 1);
                        (call core.int_le,
                            (call core.int_nonneg, (case_two (lam [_: two] nat_type), hsk1, (call core.nat_succ, hsk1), (var t))),
                            (call core.int_nonneg, (shift sk, 0, 1)))
                    });
                    let b0 = (call order_laws.int_le_trans, (call core.int_nonneg, hsk), (call core.int_nonneg, (var k)),
                        (call core.int_nonneg, sk), (var ih), (call nat_le_succ_self, (var k)));
                    (case_two cm, b0, (call nat_le_succ_mono, hsk, (var k), (var ih)), (call bitwise_ops.nat_lsb, sk))
                })
            });
            (lam [a: nat_type] (apply nrec, motive, zero_proof, succ_case, (var a)))
        }
    }?;

    // 12. nat_half_le_self : Π(a : Nat). int_le (NonNeg (nat_half a)) (NonNeg a)
    let nat_half_le_self = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: (decl core.nat)]
            (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (var a))),
                (call core.int_nonneg, (var a))))
        := {
            let motive = (lam [a: nat_type]
                (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (var a))),
                    (call core.int_nonneg, (var a))));
            let zero_proof = (call order_laws.int_le_refl, (decl core.int_zero));
            let succ_case = (lam [
                k: nat_type,
                _ih: (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (var k))),
                    (call core.int_nonneg, (var k))),
            ] {
                let sk = (call core.nat_succ, (var k));
                (call order_laws.int_le_trans, (call core.int_nonneg, (call bitwise_ops.nat_half, sk)),
                    (call core.int_nonneg, (var k)), (call core.int_nonneg, sk),
                    (call nat_half_succ_le, (var k)), (call nat_le_succ_self, (var k)))
            });
            (lam [a: nat_type] (apply nrec, motive, zero_proof, succ_case, (var a)))
        }
    }?;

    // 13. nat_half_le_pred : Π(a f : Nat). int_le (NonNeg a) (NonNeg (S f)) -> int_le (NonNeg (nat_half a)) (NonNeg f)
    let nat_half_le_pred = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type, f: nat_type]
            (arrow
                (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f)))),
                (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (var a))),
                    (call core.int_nonneg, (var f)))))
        := {
            let motive = (lam [a: nat_type]
                (pi [f: nat_type]
                    (arrow
                        (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f)))),
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, (var a))),
                            (call core.int_nonneg, (var f))))));
            let zero_case = (lam [
                f: nat_type,
                _h: (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var f)))),
            ] {
                let nf = (call core.int_nonneg, (var f));
                (ascribe (call core.int_le, (decl core.int_zero), nf), (pair (var f), (call order_laws.int_add_zero_left, nf)))
            });
            let succ_case = (lam [k: nat_type] {
                let index_term = (var k);
                let induction_hypothesis_type = (pi [f: nat_type] {
                    let k1 = (shift index_term, 0, 1);
                    (arrow (call core.int_le, (call core.int_nonneg, k1), (call core.int_nonneg, (call core.nat_succ, (var f)))),
                        (call core.int_le, (call core.int_nonneg, (call bitwise_ops.nat_half, k1)), (call core.int_nonneg, (var f))))
                });
                (lam [
                    _ih: induction_hypothesis_type,
                    f: nat_type,
                    h: (call core.int_le, (call core.int_nonneg, (call core.nat_succ, (var k))),
                        (call core.int_nonneg, (call core.nat_succ, (var f)))),
                ]
                    (call order_laws.int_le_trans,
                        (call core.int_nonneg, (call bitwise_ops.nat_half, (call core.nat_succ, (var k)))),
                        (call core.int_nonneg, (var k)), (call core.int_nonneg, (var f)),
                        (call nat_half_succ_le, (var k)), (call nat_le_pred_of_succ, (var k), (var f), (var h))))
            });
            (lam [a: nat_type] (apply nrec, motive, zero_case, succ_case, (var a)))
        }
    }?;

    // 14. nat_eq_zero_of_le_zero : Π(a : Nat). int_le (NonNeg a) (NonNeg 0) -> Id Nat a 0
    let nat_eq_zero_of_le_zero = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        (pi [a: nat_type]
            (arrow (call core.int_le, (call core.int_nonneg, (var a)), (decl core.int_zero)),
                (id nat_type, (var a), (decl core.nat_zero))))
        := (lam [a: (decl core.nat), h: (call core.int_le, (call core.int_nonneg, (var a)), (decl core.int_zero))] {
            let na = (call core.int_nonneg, (var a));
            let eq_i = (call order_laws.int_le_antisym, na, (decl core.int_zero), (var h),
                (ascribe (call core.int_le, (decl core.int_zero), na), (pair (var a), (call order_laws.int_add_zero_left, na))));
            (call int_nonneg_inj, (var a), (decl core.nat_zero), eq_i)
        })
    }?;

    // 15. nat_bit_op_zero_zero : Π(op). Id Two (op 0 0) 0 -> Π(f : Nat). Id Nat (nat_bit_op op f 0 0) 0
    let nat_bit_op_zero_zero = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [op: (arrow two, two, two)]
        => (pi [_h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)), f: nat_type] {
            let nz = (decl core.nat_zero);
            (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (var f), nz, nz), nz)
        })
        := (lam [h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero))] {
            let operation = (var op);
            let bound_h_00_term = (var h00);
            let nz = (decl core.nat_zero);
            let motive = (lam [f: nat_type]
                (id nat_type, (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (var f), nz, nz), nz));
            let zero_proof = (refl nat_type, nz);
            let succ_case = (lam [
                f: nat_type,
                ih: (id nat_type, (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (var f), nz, nz), nz),
            ] {
                let op2 = (shift operation, 0, 2);
                let current_term = (call bitwise_ops.nat_bit_op, op2, (var f), nz, nz);
                let op00 = (apply op2, (two_zero), (two_zero));
                let e1 = (cong two, nat_type, (lam [t: two] (call bitwise_ops.nat_bit_cons, (var t), (shift current_term, 0, 1))), op00,
                    (two_zero), (shift bound_h_00_term, 0, 2));
                (trans nat_type, (call bitwise_ops.nat_bit_cons, op00, current_term), (call core.nat_double, current_term), nz,
                    e1, (cong nat_type, nat_type, (decl core.nat_double), current_term, nz, (var ih)))
            });
            (lam [f: nat_type]
                (apply nrec, (shift motive, 0, 1), (shift zero_proof, 0, 1), (shift succ_case, 0, 1), (var f)))
        })
    }?;

    // 16. nat_bit_op_fuel_indep :
    //     Π(op). Id Two (op 0 0) 0 ->
    //     Π(f1 f2 a y : Nat).
    //       NonNeg a <= NonNeg f1 -> NonNeg y <= NonNeg f1 ->
    //       NonNeg a <= NonNeg f2 -> NonNeg y <= NonNeg f2 ->
    //       Id Nat (nat_bit_op op f1 a y) (nat_bit_op op f2 a y)
    let nat_bit_op_fuel_indep = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        let nz = (decl core.nat_zero);
        [op: (arrow two, two, two)]
        => (pi [
            _h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)),
            f1: nat_type,
            f2: nat_type,
            a: nat_type,
            y: nat_type,
        ] {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let nf1 = (call core.int_nonneg, (var f1));
            let integer_nonneg_application_2 = (call core.int_nonneg, (var f2));
            let goal = (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (var f1), (var a), (var y)),
                (call bitwise_ops.nat_bit_op, (var op), (var f2), (var a), (var y)));
            (arrow (call core.int_le, na, nf1), (call core.int_le, ny, nf1), (call core.int_le, na, integer_nonneg_application_2),
                (call core.int_le, ny, integer_nonneg_application_2), goal)
        })
        := (lam [h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero))] {
            let operation = (var op);
            let motive = (lam [f1: nat_type] {
                let op1 = (shift operation, 0, 1);
                (pi [f2: nat_type, a: nat_type, y: nat_type] {
                    let shifted_term_4 = (shift op1, 0, 3);
                    let na = (call core.int_nonneg, (var a));
                    let ny = (call core.int_nonneg, (var y));
                    let nf1 = (call core.int_nonneg, (var f1));
                    let integer_nonneg_application_2 = (call core.int_nonneg, (var f2));
                    let goal = (id nat_type, (call bitwise_ops.nat_bit_op, shifted_term_4, (var f1), (var a), (var y)),
                        (call bitwise_ops.nat_bit_op, shifted_term_4, (var f2), (var a), (var y)));
                    (arrow (call core.int_le, na, nf1), (call core.int_le, ny, nf1), (call core.int_le, na, integer_nonneg_application_2),
                        (call core.int_le, ny, integer_nonneg_application_2), goal)
                })
            });
            let z_case = (lam [
                f2: nat_type,
                a: nat_type,
                y: nat_type,
                ha1: (call core.int_le, (call core.int_nonneg, (var a)), (decl core.int_zero)),
                hy1: (call core.int_le, (call core.int_nonneg, (var y)), (decl core.int_zero)),
                _ha2: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var f2))),
                _hy2: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (var f2))),
            ] {
                let operation = (var op);
                let f2 = (var f2);
                let right_term = (var y);
                let bitwise_result_on_two_zeros = (call bitwise_ops.nat_bit_op, operation, f2, nz, nz);
                let e2 = (cong nat_type, nat_type,
                    (lam [t: nat_type]
                        (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (shift f2, 0, 1), nz, (var t))),
                    nz, right_term,
                    (sym nat_type, right_term, nz, (call nat_eq_zero_of_le_zero, right_term, (var hy1))));
                let f_a = (lam [t: nat_type]
                    (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (shift f2, 0, 1), (var t), (shift right_term, 0, 1)));
                let e3 = (cong nat_type, nat_type, f_a, nz, (var a),
                    (sym nat_type, (var a), nz, (call nat_eq_zero_of_le_zero, (var a), (var ha1))));
                (trans_chain nat_type, nz,
                    [bitwise_result_on_two_zeros, (sym nat_type, bitwise_result_on_two_zeros, nz, (call nat_bit_op_zero_zero, operation, (var h00), f2))],
                    [(call bitwise_ops.nat_bit_op, operation, f2, nz, right_term), e2],
                    [(call bitwise_ops.nat_bit_op, operation, f2, (var a), right_term), e3])
            });
            let s_case = (lam [f1: nat_type, ih: (apply (shift motive, 0, 1), (var f1))] {
                let natural_successor_1 = (call core.nat_succ, (var f1));
                let mot_f2 = (lam [f2: nat_type] {
                    let op3 = (shift operation, 0, 3);
                    let sf1_1 = (shift natural_successor_1, 0, 1);
                    (pi [a: nat_type, y: nat_type] {
                        let shifted_term_5 = (shift op3, 0, 2);
                        let shifted_term_3 = (shift sf1_1, 0, 2);
                        let na = (call core.int_nonneg, (var a));
                        let ny = (call core.int_nonneg, (var y));
                        let nsf1 = (call core.int_nonneg, shifted_term_3);
                        let integer_nonneg_application_2 = (call core.int_nonneg, (var f2));
                        let goal = (id nat_type, (call bitwise_ops.nat_bit_op, shifted_term_5, shifted_term_3, (var a), (var y)),
                            (call bitwise_ops.nat_bit_op, shifted_term_5, (var f2), (var a), (var y)));
                        (arrow (call core.int_le, na, nsf1), (call core.int_le, ny, nsf1), (call core.int_le, na, integer_nonneg_application_2),
                            (call core.int_le, ny, integer_nonneg_application_2), goal)
                    })
                });
                let f2_z = (lam [
                    a: nat_type,
                    y: nat_type,
                    _ha1: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f1)))),
                    _hy1: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (call core.nat_succ, (var f1)))),
                    ha2: (call core.int_le, (call core.int_nonneg, (var a)), (decl core.int_zero)),
                    hy2: (call core.int_le, (call core.int_nonneg, (var y)), (decl core.int_zero)),
                ] {
                    let operation = (var op);
                    let natural_successor_1 = (call core.nat_succ, (var f1));
                    let right_term = (var y);
                    let f_a = (lam [t: nat_type]
                        (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (shift natural_successor_1, 0, 1), (var t), (shift right_term, 0, 1)));
                    let e2 = (cong nat_type, nat_type,
                        (lam [t: nat_type]
                            (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (shift natural_successor_1, 0, 1), nz, (var t))),
                        right_term, nz, (call nat_eq_zero_of_le_zero, right_term, (var hy2)));
                    (trans_chain nat_type, (call bitwise_ops.nat_bit_op, operation, natural_successor_1, (var a), right_term),
                        [(call bitwise_ops.nat_bit_op, operation, natural_successor_1, nz, right_term), (cong nat_type, nat_type, f_a, (var a), nz, (call nat_eq_zero_of_le_zero, (var a), (var ha2)))],
                        [(call bitwise_ops.nat_bit_op, operation, natural_successor_1, nz, nz), e2],
                        [nz, (call nat_bit_op_zero_zero, operation, (var h00), natural_successor_1)])
                });
                let f2_s = (lam [
                    f2: nat_type,
                    _ih2: (apply (shift mot_f2, 0, 1), (var f2)),
                    a: nat_type,
                    y: nat_type,
                    ha1: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f1)))),
                    hy1: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (call core.nat_succ, (var f1)))),
                    ha2: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var f2)))),
                    hy2: (call core.int_le, (call core.int_nonneg, (var y)), (call core.int_nonneg, (call core.nat_succ, (var f2)))),
                ] {
                    let ha = (call bitwise_ops.nat_half, (var a));
                    let hy = (call bitwise_ops.nat_half, (var y));
                    let hi_eq = (apply (var ih), (var f2), ha, hy, (call nat_half_le_pred, (var a), (var f1), (var ha1)),
                        (call nat_half_le_pred, (var y), (var f1), (var hy1)),
                        (call nat_half_le_pred, (var a), (var f2), (var ha2)),
                        (call nat_half_le_pred, (var y), (var f2), (var hy2)));
                    let bit = (apply (var op), (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_lsb, (var y)));
                    (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift bit, 0, 1), (var t))),
                        (call bitwise_ops.nat_bit_op, (var op), (var f1), ha, hy),
                        (call bitwise_ops.nat_bit_op, (var op), (var f2), ha, hy), hi_eq)
                });
                (lam [f2: nat_type]
                    (apply nrec, (shift mot_f2, 0, 1), (shift f2_z, 0, 1), (shift f2_s, 0, 1), (var f2)))
            });
            (lam [f1: nat_type]
                (apply nrec, (shift motive, 0, 1), (shift z_case, 0, 1), (shift s_case, 0, 1), (var f1)))
        })
    }?;

    // 17. Helper: nat_le_add_left : Π(a y : Nat). NonNeg a <= NonNeg (nat_add a y)
    //     and nat_le_add_right : Π(a y : Nat). NonNeg y <= NonNeg (nat_add a y)
    let nat_le_add_left = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        [a: nat_type, y: nat_type]
        => (call core.int_le, (call core.int_nonneg, (var a)),
            (call core.int_nonneg, (call core.nat_add, (var a), (var y))))
        := (ascribe
            (call core.int_le, (call core.int_nonneg, (var a)),
                (call core.int_nonneg, (call core.nat_add, (var a), (var y)))),
            (pair (var y), (call order_laws.int_add_nonneg_add, (var a), (var y))))
    }?;

    let nat_le_add_right = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        [a: nat_type, y: nat_type]
        => (call core.int_le, (call core.int_nonneg, (var y)),
            (call core.int_nonneg, (call core.nat_add, (var a), (var y))))
        := {
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let nay = (call core.int_nonneg, (call core.nat_add, (var a), (var y)));
            (ascribe (call core.int_le, ny, nay),
                (pair (var a),
                    (trans int_type, (call core.int_add, ny, na), (call core.int_add, na, ny), nay,
                        (call order_laws.int_add_comm, ny, na),
                        (call order_laws.int_add_nonneg_add, (var a), (var y)))))
        }
    }?;

    // 18. nat_bit_op_unfold :
    //     Π(op). Id Two (op 0 0) 0 -> Π(a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add a y) a y)
    //              (nat_bit_cons (op (nat_lsb a) (nat_lsb y))
    //                            (nat_bit_op op (nat_add (nat_half a) (nat_half y)) (nat_half a) (nat_half y)))
    let nat_bit_op_unfold = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        [op: (arrow two, two, two)]
        => (pi [_h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)), a: nat_type, y: nat_type] {
            let ha = (call bitwise_ops.nat_half, (var a));
            let hy = (call bitwise_ops.nat_half, (var y));
            let rhs = (call bitwise_ops.nat_bit_cons,
                (apply (var op), (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_lsb, (var y))),
                (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, ha, hy), ha, hy));
            (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, (var a), (var y)), (var a), (var y)),
                rhs)
        })
        := (lam [h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)), a: nat_type, y: nat_type] {
            let fuel_sum = (call core.nat_add, (var a), (var y));
            let sf = (call core.nat_succ, fuel_sum);
            let ha = (call bitwise_ops.nat_half, (var a));
            let hy = (call bitwise_ops.nat_half, (var y));
            let hf = (call core.nat_add, ha, hy);
            let na = (call core.int_nonneg, (var a));
            let ny = (call core.int_nonneg, (var y));
            let nf = (call core.int_nonneg, fuel_sum);
            let nsf = (call core.int_nonneg, sf);
            let a_le_f = (call nat_le_add_left, (var a), (var y));
            let y_le_f = (call nat_le_add_right, (var a), (var y));
            let f_le_sf = (call nat_le_succ_self, fuel_sum);
            let e1 = (call nat_bit_op_fuel_indep, (var op), (var h00), fuel_sum, sf, (var a), (var y), a_le_f, y_le_f,
                (call order_laws.int_le_trans, na, nf, nsf, a_le_f, f_le_sf),
                (call order_laws.int_le_trans, ny, nf, nsf, y_le_f, f_le_sf));
            let hi_eq = (call nat_bit_op_fuel_indep, (var op), (var h00), fuel_sum, hf, ha, hy,
                (call order_laws.int_le_trans, (call core.int_nonneg, ha), na, nf, (call nat_half_le_self, (var a)), a_le_f),
                (call order_laws.int_le_trans, (call core.int_nonneg, hy), ny, nf, (call nat_half_le_self, (var y)), y_le_f),
                (call nat_le_add_left, ha, hy), (call nat_le_add_right, ha, hy));
            let bit = (apply (var op), (call bitwise_ops.nat_lsb, (var a)), (call bitwise_ops.nat_lsb, (var y)));
            let e2 = (cong nat_type, nat_type, (lam [t: nat_type] (call bitwise_ops.nat_bit_cons, (shift bit, 0, 1), (var t))),
                (call bitwise_ops.nat_bit_op, (var op), fuel_sum, ha, hy),
                (call bitwise_ops.nat_bit_op, (var op), hf, ha, hy), hi_eq);
            (trans nat_type, (call bitwise_ops.nat_bit_op, (var op), fuel_sum, (var a), (var y)),
                (call bitwise_ops.nat_bit_op, (var op), sf, (var a), (var y)),
                (call bitwise_ops.nat_bit_cons, bit, (call bitwise_ops.nat_bit_op, (var op), hf, ha, hy)), e1,
                e2)
        })
    }?;

    // 19. nat_bit_op_step_cons :
    //     Π(op). Id Two (op 0 0) 0 -> Π(ba bb : Two) (a y : Nat).
    //       Id Nat (nat_bit_op op (nat_add (bit_cons ba a) (bit_cons bb y)) (bit_cons ba a) (bit_cons bb y))
    //              (bit_cons (op ba bb) (nat_bit_op op (nat_add a y) a y))
    let nat_bit_op_step_cons = define_theorem! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        [op: (arrow two, two, two)]
        => (pi [
            _h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)),
            ba: two,
            bb: two,
            a: nat_type,
            y: nat_type,
        ] {
            let ca = (call bitwise_ops.nat_bit_cons, (var ba), (var a));
            let cy = (call bitwise_ops.nat_bit_cons, (var bb), (var y));
            let rhs = (call bitwise_ops.nat_bit_cons, (apply (var op), (var ba), (var bb)),
                (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, (var a), (var y)), (var a), (var y)));
            (id nat_type, (call bitwise_ops.nat_bit_op, (var op), (call core.nat_add, ca, cy), ca, cy), rhs)
        })
        := (lam [
            h00: (id two, (apply (var op), (two_zero), (two_zero)), (two_zero)),
            ba: two,
            bb: two,
            a: nat_type,
            y: nat_type,
        ] {
            let operation = (var op);
            let ba = (var ba);
            let left_term = (var a);
            let ca = (call bitwise_ops.nat_bit_cons, ba, left_term);
            let cy = (call bitwise_ops.nat_bit_cons, (var bb), (var y));
            let lca = (call bitwise_ops.nat_lsb, ca);
            let lcy = (call bitwise_ops.nat_lsb, cy);
            let hca = (call bitwise_ops.nat_half, ca);
            let hcy = (call bitwise_ops.nat_half, cy);
            let hi_h = (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, hca, hcy), hca, hcy);
            let e_b1 = (cong two, nat_type,
                (lam [t: two]
                    (call bitwise_ops.nat_bit_cons, (apply (shift operation, 0, 1), (var t), (shift lcy, 0, 1)), (shift hi_h, 0, 1))),
                lca, ba, (call nat_lsb_bit_cons, ba, left_term));
            let e_b2 = (cong two, nat_type,
                (lam [t: two]
                    (call bitwise_ops.nat_bit_cons, (apply (shift operation, 0, 1), (shift ba, 0, 1), (var t)), (shift hi_h, 0, 1))),
                lcy, (var bb), (call nat_lsb_bit_cons, (var bb), (var y)));
            let bit = (apply operation, ba, (var bb));
            let e_h1 = (cong nat_type, nat_type,
                (lam [t: nat_type] {
                    let hcy1 = (shift hcy, 0, 1);
                    (call bitwise_ops.nat_bit_cons, (shift bit, 0, 1),
                        (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, (var t), hcy1), (var t), hcy1))
                }),
                hca, left_term, (call nat_half_bit_cons, ba, left_term));
            let e_h2 = (cong nat_type, nat_type,
                (lam [t: nat_type] {
                    let a1 = (shift left_term, 0, 1);
                    (call bitwise_ops.nat_bit_cons, (shift bit, 0, 1),
                        (call bitwise_ops.nat_bit_op, (shift operation, 0, 1), (call core.nat_add, a1, (var t)), a1, (var t)))
                }),
                hcy, (var y), (call nat_half_bit_cons, (var bb), (var y)));
            let natural_bit_cons_application_4 = (call bitwise_ops.nat_bit_cons, bit,
                (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, left_term, hcy), left_term, hcy));
            let natural_bit_cons_application_5 = (call bitwise_ops.nat_bit_cons, bit,
                (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, left_term, (var y)), left_term, (var y)));
            (trans_chain nat_type, (call bitwise_ops.nat_bit_op, operation, (call core.nat_add, ca, cy), ca, cy),
                [(call bitwise_ops.nat_bit_cons, (apply operation, lca, lcy), hi_h), (call nat_bit_op_unfold, operation, (var h00), ca, cy)],
                [(call bitwise_ops.nat_bit_cons, (apply operation, ba, lcy), hi_h), e_b1],
                [(call bitwise_ops.nat_bit_cons, bit, hi_h), e_b2], [natural_bit_cons_application_4, e_h1], [natural_bit_cons_application_5, e_h2])
        })
    }?;
    Some(NatBitLemmas {
        int_nonneg_inj,
        nat_reconstruct,
        nat_le_succ_mono,
        nat_le_succ_self,
        nat_le_pred_of_succ,
        nat_half_le_pred,
        nat_eq_zero_of_le_zero,
        nat_le_add_left,
        nat_le_add_right,
        nat_bit_op_unfold,
        nat_bit_op_step_cons,
    })
}

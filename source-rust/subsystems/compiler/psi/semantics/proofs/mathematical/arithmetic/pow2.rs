// Emits checked power-of-two definitions (`nat_pow2`, `int_pow2`) and their monotonicity, additive, and binary step laws.

use super::*;

pub(super) fn emit_pow2_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
) -> Option<IntegerPow2Laws> {
    // 1. nat_pow2 : Nat -> Int
    //    nat_pow2 Zero = int_one
    //    nat_pow2 (Succ n) = int_double (nat_pow2 n)
    let nat_pow2 = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.nat), (decl core.int))
        := {
            let motive = (lam [_: nat_type] int_type);
            let zero_case = (decl core.int_one);
            let succ_case = (lam [_k: nat_type, ih: int_type] (call core.int_double, (var ih)));
            (lam [k: nat_type] (apply nrec, motive, zero_case, succ_case, (var k)))
        }
    }?;

    // 2. int_pow2 : Int -> Int
    //    int_pow2 (NonNeg k) = nat_pow2 k
    //    int_pow2 (NegSucc _) = int_zero
    let int_pow2 = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (arrow (decl core.int), (decl core.int))
        := {
            let motive = (lam [_: int_type] int_type);
            let nonneg = (lam [k: (decl core.nat)] (call nat_pow2, (var k)));
            let negsucc = (lam [_k: (decl core.nat)] (decl core.int_zero));
            (lam [x: int_type] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 3. nat_pow2_nonneg : Π(k : Nat). int_le int_zero (nat_pow2 k)
    let nat_pow2_nonneg = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: (decl core.nat)] (call core.int_le, (decl core.int_zero), (call nat_pow2, (var k))))
        := {
            let motive = (lam [k: nat_type] (call core.int_le, (decl core.int_zero), (call nat_pow2, (var k))));
            let z_case = (ascribe (call core.int_le, (decl core.int_zero), (decl core.int_one)),
                (pair (call core.nat_succ, (decl core.nat_zero)), (refl int_type, (decl core.int_one))));
            let s_case = (lam [k: nat_type, ih: (call core.int_le, (decl core.int_zero), (call nat_pow2, (var k)))] {
                let int_zero_term = (decl core.int_zero);
                let pk = (call nat_pow2, (var k));
                let pk_pk = (call core.int_add, pk, pk);
                let dpk = (call core.int_double, pk);
                (call order_laws.int_le_subst_right, int_zero_term, pk_pk, dpk,
                    (sym int_type, dpk, pk_pk, (call order_laws.int_double_eq_add, pk)),
                    (call order_laws.int_add_monotone_both, int_zero_term, pk, int_zero_term, pk, (var ih), (var ih)))
            });
            (lam [k: nat_type] (apply nrec, motive, z_case, s_case, (var k)))
        }
    }?;

    // 4. nat_pow2_le_double : Π(k : Nat). int_le (nat_pow2 k) (nat_pow2 (Succ k))
    let nat_pow2_le_double = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [k: (decl core.nat)]
        => (call core.int_le, (call nat_pow2, (var k)), (call nat_pow2, (call core.nat_succ, (var k))))
        := {
            let pk = (call nat_pow2, (var k));
            let pk_pk = (call core.int_add, pk, pk);
            let dpk = (call core.int_double, pk);
            let raw = (call order_laws.int_add_monotone_both, pk, pk, (decl core.int_zero), pk, (call order_laws.int_le_refl, pk),
                (call nat_pow2_nonneg, (var k)));
            (call order_laws.int_le_subst_right, pk, pk_pk, dpk,
                (sym int_type, dpk, pk_pk, (call order_laws.int_double_eq_add, pk)), raw)
        }
    }?;

    // 5. nat_pow2_mono : Π(d k : Nat). int_le (nat_pow2 k) (nat_pow2 (nat_add d k))
    //    We quantify `d` before `k` so `nat_add (Succ d) k` reduces definitionally
    //    to `Succ (nat_add d k)` under `Nat.rec` on `d`, avoiding a commutativity rewrite.
    let nat_pow2_mono = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [d: nat_type, k: nat_type]
            (call core.int_le, (call nat_pow2, (var k)), (call nat_pow2, (call core.nat_add, (var d), (var k)))))
        := {
            let motive = (lam [d: nat_type]
                (pi [k: nat_type]
                    (call core.int_le, (call nat_pow2, (var k)), (call nat_pow2, (call core.nat_add, (var d), (var k))))));
            let z_case = (lam [k: nat_type] (call order_laws.int_le_refl, (call nat_pow2, (var k))));
            let s_case = (lam [
                d: nat_type,
                ih: (pi [k: nat_type]
                    (call core.int_le, (call nat_pow2, (var k)), (call nat_pow2, (call core.nat_add, (var d), (var k))))),
                k: nat_type,
            ] {
                let dk = (call core.nat_add, (var d), (var k));
                (call order_laws.int_le_trans, (call nat_pow2, (var k)), (call nat_pow2, dk),
                    (call nat_pow2, (call core.nat_succ, dk)), (apply (var ih), (var k)),
                    (call nat_pow2_le_double, dk))
            });
            (lam [d: nat_type] (apply nrec, motive, z_case, s_case, (var d)))
        }
    }?;

    // 6. nat_pow2_add : Π(a y : Nat). Id Int (nat_pow2 (nat_add a y)) (int_mul (nat_pow2 a) (nat_pow2 y))
    let nat_pow2_add = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type, y: nat_type]
            (id int_type, (call nat_pow2, (call core.nat_add, (var a), (var y))),
                (call core.int_mul, (call nat_pow2, (var a)), (call nat_pow2, (var y)))))
        := {
            let motive = (lam [a: nat_type]
                (pi [y: nat_type]
                    (id int_type, (call nat_pow2, (call core.nat_add, (var a), (var y))),
                        (call core.int_mul, (call nat_pow2, (var a)), (call nat_pow2, (var y))))));
            let z_case = (lam [y: nat_type] {
                let py = (call nat_pow2, (var y));
                (sym int_type, (call core.int_mul, (decl core.int_one), py), py, (call mul_laws.int_mul_one_left, py))
            });
            let s_case = (lam [a: nat_type] {
                let ih_ty = (pi [y: nat_type]
                    (id int_type, (call nat_pow2, (call core.nat_add, (var a), (var y))),
                        (call core.int_mul, (call nat_pow2, (var a)), (call nat_pow2, (var y)))));
                (lam [ih: ih_ty, y: nat_type] {
                    let pay = (call nat_pow2, (call core.nat_add, (var a), (var y)));
                    let pa = (call nat_pow2, (var a));
                    let py = (call nat_pow2, (var y));
                    let pa_py = (call core.int_mul, pa, py);
                    let mid = (call core.int_double, pa_py);
                    let rhs = (call core.int_mul, (call core.int_double, pa), py);
                    (trans int_type, (call core.int_double, pay), mid, rhs,
                        (cong int_type, int_type, (decl core.int_double), pay, pa_py, (apply (var ih), (var y))),
                        (sym int_type, rhs, mid, (call mul_laws.int_double_mul, pa, py)))
                })
            });
            (lam [a: nat_type] (apply nrec, motive, z_case, s_case, (var a)))
        }
    }?;

    // 7. int_pow2_zero : Id Int (int_pow2 int_zero) int_one
    let int_pow2_zero = define_term! { arena, declarations,
        (id (decl core.int), (call int_pow2, (decl core.int_zero)), (decl core.int_one))
        := (refl (decl core.int), (decl core.int_one))
    }?;

    // 8. int_pow2_add : Π(a y : Int). 0 <= a -> 0 <= y -> Id Int (int_pow2 (a + y)) (int_pow2 a * int_pow2 y)
    let int_pow2_add = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => {
            let concl = (id int_type, (call int_pow2, (call core.int_add, (var a), (var y))),
                (call core.int_mul, (call int_pow2, (var a)), (call int_pow2, (var y))));
            (arrow (call core.int_le, (decl core.int_zero), (var a)), (call core.int_le, (decl core.int_zero), (var y)),
                concl)
        }
        := (lam [
            ha: (call core.int_le, (decl core.int_zero), (var a)),
            hy: (call core.int_le, (decl core.int_zero), (var y)),
        ] {
            let ka = (fst (var ha));
            let ky = (fst (var hy));
            let nka = (call core.int_nonneg, ka);
            let nky = (call core.int_nonneg, ky);
            let z_nka = (call core.int_add, (decl core.int_zero), nka);
            let z_nky = (call core.int_add, (decl core.int_zero), nky);
            let nka_eq_a = (trans int_type, nka, z_nka, (var a), (sym int_type, z_nka, nka, (call order_laws.int_add_zero_left, nka)),
                (snd (var ha)));
            let nky_eq_y = (trans int_type, nky, z_nky, (var y), (sym int_type, z_nky, nky, (call order_laws.int_add_zero_left, nky)),
                (snd (var hy)));
            let nka_nky = (call core.int_add, nka, nky);
            let n_sum_k = (call core.int_nonneg, (call core.nat_add, ka, ky));
            let pky = (call int_pow2, nky);
            let pa = (call int_pow2, (var a));
            let lambda_term_4 = (lam [_w: int_type]
                (call core.int_mul, (call int_pow2, (var _w)), (call int_pow2, (call core.int_nonneg, (fst (var hy))))));
            let e1 = (cong int_type, int_type, (lam [_w: int_type] (call int_pow2, (call core.int_add, (var _w), (var y)))), (var a),
                nka, (sym int_type, nka, (var a), nka_eq_a));
            let e2 = (cong int_type, int_type,
                (lam [_w: int_type]
                    (call int_pow2, (call core.int_add, (call core.int_nonneg, (fst (var ha))), (var _w)))),
                (var y), nky, (sym int_type, nky, (var y), nky_eq_y));
            let congruence_proof_6 = (cong int_type, int_type,
                (lam [_w: int_type] (call core.int_mul, (call int_pow2, (var a)), (call int_pow2, (var _w)))),
                nky, (var y), nky_eq_y);
            (trans_chain int_type, (call int_pow2, (call core.int_add, (var a), (var y))),
                [(call int_pow2, (call core.int_add, nka, (var y))), e1], [(call int_pow2, nka_nky), e2],
                [(call int_pow2, n_sum_k), (cong int_type, int_type, (decl int_pow2), nka_nky, n_sum_k, (call order_laws.int_add_nonneg_add, ka, ky))],
                [(call core.int_mul, (call int_pow2, nka), pky), (call nat_pow2_add, ka, ky)],
                [(call core.int_mul, pa, pky), (cong int_type, int_type, lambda_term_4, nka, (var a), nka_eq_a)],
                [(call core.int_mul, pa, (call int_pow2, (var y))), congruence_proof_6])
        })
    }?;

    // 9. int_pow2_succ : Π(a : Int). 0 <= a -> Id Int (int_pow2 (a + 1)) (int_double (int_pow2 a))
    let int_pow2_succ = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => {
            let concl = (id int_type, (call int_pow2, (call core.int_add, (var a), (decl core.int_one))),
                (call core.int_double, (call int_pow2, (var a))));
            (arrow (call core.int_le, (decl core.int_zero), (var a)), concl)
        }
        := (lam [ha: (call core.int_le, (decl core.int_zero), (var a))] {
            let one = (decl core.int_one);
            let zero_le_one = (ascribe (call core.int_le, (decl core.int_zero), one),
                (pair (call core.nat_succ, (decl core.nat_zero)), (refl int_type, one)));
            let a1 = (call core.int_add, (var a), one);
            let one_a = (call core.int_add, one, (var a));
            let pa = (call int_pow2, (var a));
            let one_pa = (call core.int_mul, one, pa);
            (trans_chain int_type, (call int_pow2, a1),
                [(call int_pow2, one_a), (cong int_type, int_type, (decl int_pow2), a1, one_a, (call order_laws.int_add_comm, (var a), one))],
                [(call core.int_mul, (call int_pow2, one), pa), (call int_pow2_add, one, (var a), zero_le_one, (var ha))],
                [(call core.int_double, one_pa), (call mul_laws.int_double_mul, one, pa)],
                [(call core.int_double, pa), (cong int_type, int_type, (decl core.int_double), one_pa, pa, (call mul_laws.int_mul_one_left, pa))])
        })
    }?;

    // 10. int_pow2_double : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_double a)) (int_mul (int_pow2 a) (int_pow2 a))
    let int_pow2_double = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => {
            let pa = (call int_pow2, (var a));
            (arrow (call core.int_le, (decl core.int_zero), (var a)),
                (id int_type, (call int_pow2, (call core.int_double, (var a))), (call core.int_mul, pa, pa)))
        }
        := (lam [ha: (call core.int_le, (decl core.int_zero), (var a))] {
            let da = (call core.int_double, (var a));
            let aa = (call core.int_add, (var a), (var a));
            let pa = (call int_pow2, (var a));
            (trans int_type, (call int_pow2, da), (call int_pow2, aa), (call core.int_mul, pa, pa),
                (cong int_type, int_type, (decl int_pow2), da, aa, (call order_laws.int_double_eq_add, (var a))),
                (call int_pow2_add, (var a), (var a), (var ha), (var ha)))
        })
    }?;

    // 11. int_pow2_odd : Π(a : Int). 0 <= a -> Id Int (int_pow2 (int_odd a)) (int_double (int_mul (int_pow2 a) (int_pow2 a)))
    let int_pow2_odd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => {
            let pa = (call int_pow2, (var a));
            (arrow (call core.int_le, (decl core.int_zero), (var a)),
                (id int_type, (call int_pow2, (call core.int_odd, (var a))),
                    (call core.int_double, (call core.int_mul, pa, pa))))
        }
        := (lam [ha: (call core.int_le, (decl core.int_zero), (var a))] {
            let zero = (decl core.int_zero);
            let da = (call core.int_double, (var a));
            let aa = (call core.int_add, (var a), (var a));
            let zero_le_da = (call order_laws.int_le_subst_right, zero, aa, da,
                (sym int_type, da, aa, (call order_laws.int_double_eq_add, (var a))),
                (call order_laws.int_add_monotone_both, zero, (var a), zero, (var a), (var ha), (var ha)));
            let oa = (call core.int_odd, (var a));
            let da1 = (call core.int_add, da, (decl core.int_one));
            let pda = (call int_pow2, da);
            let pa = (call int_pow2, (var a));
            let papa = (call core.int_mul, pa, pa);
            (trans_chain int_type, (call int_pow2, oa),
                [(call int_pow2, da1), (cong int_type, int_type, (decl int_pow2), oa, da1, (call order_laws.int_odd_eq_add, (var a)))],
                [(call core.int_double, pda), (call int_pow2_succ, da, zero_le_da)],
                [(call core.int_double, papa), (cong int_type, int_type, (decl core.int_double), pda, papa, (call int_pow2_double, (var a), (var ha)))])
        })
    }?;

    // 12. int_pow2_mono : Π(a y : Int). 0 <= a -> a <= y -> int_le (int_pow2 a) (int_pow2 y)
    let int_pow2_mono = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            ha: (call core.int_le, (decl core.int_zero), (var a)),
            hay: (call core.int_le, (var a), (var y)),
        ]
        => (call core.int_le, (call int_pow2, (var a)), (call int_pow2, (var y)))
        := {
            let ka = (fst (var ha));
            let witness_diff = (fst (var hay));
            let nka = (call core.int_nonneg, ka);
            let nd = (call core.int_nonneg, witness_diff);
            let z_nka = (call core.int_add, (decl core.int_zero), nka);
            let nka_eq_a = (trans int_type, nka, z_nka, (var a), (sym int_type, z_nka, nka, (call order_laws.int_add_zero_left, nka)),
                (snd (var ha)));
            let ndka = (call core.int_nonneg, (call core.nat_add, witness_diff, ka));
            let nd_nka = (call core.int_add, nd, nka);
            let pa = (call int_pow2, (var a));
            let pdka = (call int_pow2, ndka);
            let s1 = (call order_laws.int_le_subst_left, (call int_pow2, nka), pa, pdka,
                (cong int_type, int_type, (decl int_pow2), nka, (var a), nka_eq_a),
                (call nat_pow2_mono, witness_diff, ka));
            (call order_laws.int_le_subst_right, pa, pdka, (call int_pow2, (var y)),
                (cong int_type, int_type, (decl int_pow2), ndka, (var y),
                    (trans_chain int_type, ndka,
                        [nd_nka, (sym int_type, nd_nka, ndka, (call order_laws.int_add_nonneg_add, witness_diff, ka))],
                        [(call core.int_add, nka, nd), (call order_laws.int_add_comm, nd, nka)],
                        [(call core.int_add, (var a), nd), (cong int_type, int_type,
                                (lam [_w: int_type]
                                    (call core.int_add, (var _w), (call core.int_nonneg, (fst (var hay))))),
                                nka, (var a), nka_eq_a)],
                        [(var y), (snd (var hay))])),
                s1)
        }
    }?;

    // int_pow2_double_step : Π(a pa sq : Int). 0 <= a -> Id Int (int_pow2 a) pa -> Id Int (int_mul pa pa) sq -> Id Int (int_pow2 (int_double a)) sq
    let int_pow2_double_step = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, pa: int_type, sq: int_type]
        => {
            let function_type_1 = (arrow (id int_type, (call core.int_mul, (var pa), (var pa)), (var sq)),
                (id int_type, (call int_pow2, (call core.int_double, (var a))), (var sq)));
            (arrow (call core.int_le, (decl core.int_zero), (var a)), (id int_type, (call int_pow2, (var a)), (var pa)), function_type_1)
        }
        := (lam [
            ha: (call core.int_le, (decl core.int_zero), (var a)),
            ih: (id int_type, (call int_pow2, (var a)), (var pa)),
            emul: (id int_type, (call core.int_mul, (var pa), (var pa)), (var sq)),
        ] {
            let p2a = (call int_pow2, (var a));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (call int_pow2, (var a)))), p2a,
                (var pa), (var ih));
            (trans_chain int_type, (call int_pow2, (call core.int_double, (var a))),
                [(call core.int_mul, p2a, p2a), (call int_pow2_double, (var a), (var ha))],
                [(call core.int_mul, (var pa), p2a), e2],
                [(call core.int_mul, (var pa), (var pa)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var pa), (var _w))), p2a, (var pa), (var ih))],
                [(var sq), (var emul)])
        })
    }?;

    // int_pow2_odd_step : Π(a pa sq : Int). 0 <= a -> Id Int (int_pow2 a) pa -> Id Int (int_mul pa pa) sq -> Id Int (int_pow2 (int_odd a)) (int_double sq)
    let int_pow2_odd_step = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, pa: int_type, sq: int_type]
        => {
            let function_type_1 = (arrow (id int_type, (call core.int_mul, (var pa), (var pa)), (var sq)),
                (id int_type, (call int_pow2, (call core.int_odd, (var a))), (call core.int_double, (var sq))));
            (arrow (call core.int_le, (decl core.int_zero), (var a)), (id int_type, (call int_pow2, (var a)), (var pa)), function_type_1)
        }
        := (lam [
            ha: (call core.int_le, (decl core.int_zero), (var a)),
            ih: (id int_type, (call int_pow2, (var a)), (var pa)),
            emul: (id int_type, (call core.int_mul, (var pa), (var pa)), (var sq)),
        ] {
            let p2a = (call int_pow2, (var a));
            let m1 = (call core.int_mul, p2a, p2a);
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (call int_pow2, (var a)))), p2a,
                (var pa), (var ih));
            let e_dbl = (cong int_type, int_type, (decl core.int_double), m1, (var sq),
                (trans_chain int_type, m1, [(call core.int_mul, (var pa), p2a), e2],
                    [(call core.int_mul, (var pa), (var pa)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var pa), (var _w))), p2a, (var pa), (var ih))],
                    [(var sq), (var emul)]));
            (trans int_type, (call int_pow2, (call core.int_odd, (var a))), (call core.int_double, m1),
                (call core.int_double, (var sq)), (call int_pow2_odd, (var a), (var ha)), e_dbl)
        })
    }?;

    Some(IntegerPow2Laws {
        nat_pow2,
        int_pow2,
        nat_pow2_nonneg,
        nat_pow2_le_double,
        nat_pow2_mono,
        nat_pow2_add,
        int_pow2_zero,
        int_pow2_succ,
        int_pow2_add,
        int_pow2_double,
        int_pow2_odd,
        int_pow2_double_step,
        int_pow2_odd_step,
        int_pow2_mono,
    })
}

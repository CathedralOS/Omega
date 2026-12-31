// Emits checked `int_le`/`int_lt` order laws, binary numeral order steps, and divisor case splits over `GroupLaws`.

use super::group_laws::GroupLaws;
use super::*;

pub(super) fn emit_order_core_laws(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    group_laws: GroupLaws,
) -> Option<IntegerOrderLaws> {
    let GroupLaws {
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
    } = group_laws;
    // 26. int_le_refl : Π(a : Int). int_le a a
    let int_le_refl = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [a: (decl core.int)] (call core.int_le, (var a), (var a)))
        := (lam [a: int_type] (pair (decl core.nat_zero), (refl int_type, (var a))))
    }?;

    // 27. int_eq_to_le : Π(a y : Int). Id Int a y -> int_le a y
    let int_eq_to_le = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, h: (id int_type, (var a), (var y))]
        => (call core.int_le, (var a), (var y))
        := (pair (decl core.nat_zero), (var h))
    }?;

    // 28. int_lt_to_le : Π(a y : Int). int_lt a y -> int_le a y
    let int_lt_to_le = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, h: (call core.int_lt, (var a), (var y))]
        => (call core.int_le, (var a), (var y))
        := {
            let witness_nat = (fst (var h));
            let sk = (call core.nat_succ, witness_nat);
            let nsk = (call core.int_nonneg, sk);
            let one = (decl core.int_one);
            let nk = (call core.int_nonneg, witness_nat);
            let one_nk = (call core.int_add, one, nk);
            let a_one_nk = (call core.int_add, (var a), one_nk);
            let a1_nk = (call core.int_add, (call core.int_add, (var a), one), nk);
            let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), nsk, one_nk,
                (sym int_type, one_nk, nsk, (call int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), witness_nat)));
            (pair sk,
                (trans_chain int_type, (call core.int_add, (var a), nsk), [a_one_nk, e1],
                    [a1_nk, (sym int_type, a1_nk, a_one_nk, (call int_add_assoc, (var a), one, nk))],
                    [(var y), (snd (var h))]))
        }
    }?;

    // 29. int_le_trans : Π(a y z : Int). int_le a y -> int_le y z -> int_le a z
    let int_le_trans = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h1: (call core.int_le, (var a), (var y)),
            h2: (call core.int_le, (var y), (var z)),
        ]
        => (call core.int_le, (var a), (var z))
        := {
            let k1 = (fst (var h1));
            let k2 = (fst (var h2));
            let natural_sum_12 = (call core.nat_add, k1, k2);
            let integer_nonneg_application_1 = (call core.int_nonneg, k1);
            let nk2 = (call core.int_nonneg, k2);
            let integer_nonneg_application_12 = (call core.int_nonneg, natural_sum_12);
            let integer_sum_2 = (call core.int_add, integer_nonneg_application_1, nk2);
            let m1 = (call core.int_add, (var a), integer_sum_2);
            let a_nk1 = (call core.int_add, (var a), integer_nonneg_application_1);
            let m2 = (call core.int_add, a_nk1, nk2);
            let s1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), integer_nonneg_application_12, integer_sum_2,
                (sym int_type, integer_sum_2, integer_nonneg_application_12, (call int_add_nonneg_add, k1, k2)));
            let s3 = (cong int_type, int_type,
                (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_nonneg, (fst (var h2))))),
                a_nk1, (var y), (snd (var h1)));
            (pair natural_sum_12,
                (trans_chain int_type, (call core.int_add, (var a), integer_nonneg_application_12), [m1, s1],
                    [m2, (sym int_type, m2, m1, (call int_add_assoc, (var a), integer_nonneg_application_1, nk2))],
                    [(call core.int_add, (var y), nk2), s3], [(var z), (snd (var h2))]))
        }
    }?;

    // 30. int_add_monotone : Π(a y z : Int). int_le a y -> int_le (int_add a z) (int_add y z)
    let int_add_monotone = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type, h: (call core.int_le, (var a), (var y))]
        => (call core.int_le, (call core.int_add, (var a), (var z)), (call core.int_add, (var y), (var z)))
        := {
            let witness_nat = (fst (var h));
            let nk = (call core.int_nonneg, witness_nat);
            let z_nk = (call core.int_add, (var z), nk);
            let nk_z = (call core.int_add, nk, (var z));
            let m2 = (call core.int_add, (var a), nk_z);
            let a_nk = (call core.int_add, (var a), nk);
            let integer_sum_3 = (call core.int_add, a_nk, (var z));
            let s2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), z_nk, nk_z,
                (call int_add_comm, (var z), nk));
            (pair witness_nat,
                (trans_chain int_type, (call core.int_add, (call core.int_add, (var a), (var z)), nk),
                    [(call core.int_add, (var a), z_nk), (call int_add_assoc, (var a), (var z), nk)], [m2, s2],
                    [integer_sum_3, (sym int_type, integer_sum_3, m2, (call int_add_assoc, (var a), nk, (var z)))],
                    [(call core.int_add, (var y), (var z)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (var z))), a_nk, (var y),
                            (snd (var h)))]))
        }
    }?;

    // 31. int_lt_le_trans : Π(a y z : Int). int_lt a y -> int_le y z -> int_lt a z
    let int_lt_le_trans = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h1: (call core.int_lt, (var a), (var y)),
            h2: (call core.int_le, (var y), (var z)),
        ]
        => (call core.int_lt, (var a), (var z))
        := (call int_le_trans, (call core.int_add, (var a), (decl core.int_one)), (var y), (var z), (var h1), (var h2))
    }?;

    // 32. int_le_lt_trans : Π(a y z : Int). int_le a y -> int_lt y z -> int_lt a z
    let int_le_lt_trans = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h1: (call core.int_le, (var a), (var y)),
            h2: (call core.int_lt, (var y), (var z)),
        ]
        => (call core.int_lt, (var a), (var z))
        := {
            let one = (decl core.int_one);
            (call int_le_trans, (call core.int_add, (var a), one), (call core.int_add, (var y), one), (var z),
                (call int_add_monotone, (var a), (var y), one, (var h1)), (var h2))
        }
    }?;

    // 33. int_lt_trans : Π(a y z : Int). int_lt a y -> int_lt y z -> int_lt a z
    let int_lt_trans = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h1: (call core.int_lt, (var a), (var y)),
            h2: (call core.int_lt, (var y), (var z)),
        ]
        => (call core.int_lt, (var a), (var z))
        := (call int_lt_le_trans, (var a), (var y), (var z), (var h1), (call int_lt_to_le, (var y), (var z), (var h2)))
    }?;

    // 34-37. Substitution laws by IdEliminate
    let make_subst = |arena: &mut TermArena,
                      declarations: &mut Vec<Declaration>,
                      rel: u32,
                      left_side: bool|
     -> Option<u32> {
        define_theorem! { arena, declarations, |builder|
                    let int_type = (decl core.int);
                    [a: int_type, y: int_type, z: int_type]
                    => (expr {
        let left_term = kernel_term!(builder, (var a));
                                    let right_term = kernel_term!(builder, (var y));
                                    let third_term = kernel_term!(builder, (var z));
                                    let (eq, prem, concl) = if left_side {
                                        (
                                            kernel_term!(builder, (id int_type, left_term, right_term)),
                                            kernel_term!(builder, (call rel, left_term, third_term)),
                                            kernel_term!(builder, (call rel, right_term, third_term)),
                                        )
                                    } else {
                                        (
                                            kernel_term!(builder, (id int_type, right_term, third_term)),
                                            kernel_term!(builder, (call rel, left_term, right_term)),
                                            kernel_term!(builder, (call rel, left_term, third_term)),
                                        )
                                    };
                                    let result_type = kernel_term!(builder, (arrow prem, concl));
                                    kernel_term!(builder, (arrow eq, result_type))
        })
                    := {
                        let left_term = (var a);
                        let right_term = (var y);
                        let third_term = (var z);
                        let eq_ty = (expr if left_side {
                                        kernel_term!(builder, (id int_type, left_term, right_term))
                                    } else {
                                        kernel_term!(builder, (id int_type, right_term, third_term))
                                    });
                        (lam [eq: eq_ty] {
                            let left_term = (var a);
                            let right_term = (var y);
                            let third_term = (var z);
                            let prem_type = (expr if left_side {
                                            kernel_term!(builder, (call rel, left_term, third_term))
                                        } else {
                                            kernel_term!(builder, (call rel, left_term, right_term))
                                        });
                            (lam [h: prem_type]
                                (expr {
        let eq = kernel_term!(builder, (var eq));
                                            let hypothesis = kernel_term!(builder, (var h));
                                            let (from, to, pred) = if left_side {
                                                let left_term = kernel_term!(builder, (var a));
                                                let right_term = kernel_term!(builder, (var y));
                                                let pred = kernel_term!(builder, (lam [_w: int_type] (call rel, (var _w), (var z))));
                                                (left_term, right_term, pred)
                                            } else {
                                                let right_term = kernel_term!(builder, (var y));
                                                let third_term = kernel_term!(builder, (var z));
                                                let pred = kernel_term!(builder, (lam [_w: int_type] (call rel, (var a), (var _w))));
                                                (right_term, third_term, pred)
                                            };
                                            kernel_term!(builder, (transport int_type, pred, from, to, eq, hypothesis))
        }))
                        })
                    }
                }
    };
    let int_le_subst_left = make_subst(arena, declarations, core.int_le, true)?;
    let int_le_subst_right = make_subst(arena, declarations, core.int_le, false)?;
    let int_lt_subst_left = make_subst(arena, declarations, core.int_lt, true)?;
    let int_lt_subst_right = make_subst(arena, declarations, core.int_lt, false)?;

    // 38. int_lt_irrefl : Π(a : Int). int_lt a a -> Empty
    let int_lt_irrefl = define_term! { arena, declarations,
        let empty = (empty);
        let int_type = (decl core.int);
        (pi [a: (decl core.int)] (arrow (call core.int_lt, (var a), (var a)), empty))
        := (lam [a: int_type, h: (call core.int_lt, (var a), (var a))] {
            let witness_nat = (fst (var h));
            let nsk = (call core.int_nonneg, (call core.nat_succ, witness_nat));
            let one = (decl core.int_one);
            let nk = (call core.int_nonneg, witness_nat);
            let one_nk = (call core.int_add, one, nk);
            let a_one_nk = (call core.int_add, (var a), one_nk);
            let a1_nk = (call core.int_add, (call core.int_add, (var a), one), nk);
            let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), nsk, one_nk,
                (sym int_type, one_nk, nsk, (call int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), witness_nat)));
            (call int_add_nonneg_succ_ne_self, (var a), witness_nat,
                (trans_chain int_type, (call core.int_add, (var a), nsk), [a_one_nk, e1],
                    [a1_nk, (sym int_type, a1_nk, a_one_nk, (call int_add_assoc, (var a), one, nk))],
                    [(var a), (snd (var h))]))
        })
    }?;

    // 39. int_le_antisym : Π(a y : Int). int_le a y -> int_le y a -> Id Int a y
    let int_le_antisym = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [
            a: int_type,
            y: int_type,
            h1: (call core.int_le, (var a), (var y)),
            h2: (call core.int_le, (var y), (var a)),
        ]
        => (id int_type, (var a), (var y))
        := {
            let motive = (lam [j: nat_type]
                (arrow (id int_type, (call core.int_add, (var a), (call core.int_nonneg, (var j))), (var y)),
                    (id int_type, (var a), (var y))));
            let s_case = (lam [m: nat_type] {
                let ih_ty = (arrow (id int_type, (call core.int_add, (var a), (call core.int_nonneg, (var m))), (var y)),
                    (id int_type, (var a), (var y)));
                (lam [
                    _ih: ih_ty,
                    es: (id int_type, (call core.int_add, (var a), (call core.int_nonneg, (call core.nat_succ, (var m)))), (var y)),
                ] {
                    let k2 = (fst (var h2));
                    let sm = (call core.nat_succ, (var m));
                    let natural_sum_2 = (call core.nat_add, (var m), k2);
                    let nsm = (call core.int_nonneg, sm);
                    let nk2 = (call core.int_nonneg, k2);
                    let nsmk2 = (call core.int_nonneg, (call core.nat_succ, natural_sum_2));
                    let nsm_nk2 = (call core.int_add, nsm, nk2);
                    let m1 = (call core.int_add, (var a), nsm_nk2);
                    let a_nsm = (call core.int_add, (var a), nsm);
                    let m2 = (call core.int_add, a_nsm, nk2);
                    let p1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), nsmk2, nsm_nk2,
                        (sym int_type, nsm_nk2, nsmk2, (call int_add_nonneg_add, sm, k2)));
                    let congruence_proof_3 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (var _w), (call core.int_nonneg, (fst (var h2))))),
                        a_nsm, (var y), (var es));
                    let absurd = (call int_add_nonneg_succ_ne_self, (var a), natural_sum_2,
                        (trans_chain int_type, (call core.int_add, (var a), nsmk2), [m1, p1],
                            [m2, (sym int_type, m2, m1, (call int_add_assoc, (var a), nsm, nk2))],
                            [(call core.int_add, (var y), nk2), congruence_proof_3], [(var a), (snd (var h2))]));
                    (empty_eliminate (id int_type, (var a), (var y)), absurd)
                })
            });
            (apply nrec, motive, (lam [ez: (id int_type, (var a), (var y))] (var ez)), s_case, (fst (var h1)),
                (snd (var h1)))
        }
    }?;

    // 40-41. Discreteness: int_lt_to_add_one_le and int_add_one_le_to_lt (definitional identity!)
    let int_lt_to_add_one_le = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, h: (call core.int_lt, (var a), (var y))]
        => (call core.int_le, (call core.int_add, (var a), (decl core.int_one)), (var y))
        := (var h)
    }?;

    let int_add_one_le_to_lt = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            h: (call core.int_le, (call core.int_add, (var a), (decl core.int_one)), (var y)),
        ]
        => (call core.int_lt, (var a), (var y))
        := (var h)
    }?;

    // 42. int_add_monotone_both : Π(a y z w : Int). int_le a y -> int_le z w -> int_le (a + z) (y + w)
    let int_add_monotone_both = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type, w: int_type]
        => {
            let result_type = (arrow (call core.int_le, (var z), (var w)),
                (call core.int_le, (call core.int_add, (var a), (var z)), (call core.int_add, (var y), (var w))));
            (arrow (call core.int_le, (var a), (var y)), result_type)
        }
        := (lam [h1: (call core.int_le, (var a), (var y)), h2: (call core.int_le, (var z), (var w))] {
            let yz = (call core.int_add, (var y), (var z));
            let wy = (call core.int_add, (var w), (var y));
            let yw = (call core.int_add, (var y), (var w));
            let step2_l = (call int_le_subst_left, (call core.int_add, (var z), (var y)), yz, wy, (call int_add_comm, (var z), (var y)),
                (call int_add_monotone, (var z), (var w), (var y), (var h2)));
            (call int_le_trans, (call core.int_add, (var a), (var z)), yz, yw,
                (call int_add_monotone, (var a), (var y), (var z), (var h1)),
                (call int_le_subst_right, yz, wy, yw, (call int_add_comm, (var w), (var y)), step2_l))
        })
    }?;

    // 43. int_sub_le_antitone : Π(x a y : Int). int_le a y -> int_le (x - y) (x - a)
    let int_sub_le_antitone = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, a: int_type, y: int_type, h: (call core.int_le, (var a), (var y))]
        => (call core.int_le, (call core.int_sub, (var x), (var y)), (call core.int_sub, (var x), (var a)))
        := {
            let witness_nat = (fst (var h));
            let nk = (call core.int_nonneg, witness_nat);
            let a_nk = (call core.int_add, (var a), nk);
            let ny = (call core.int_neg, (var y));
            let n_ank = (call core.int_neg, a_nk);
            let na = (call core.int_neg, (var a));
            let nnk = (call core.int_neg, nk);
            let na_nnk = (call core.int_add, na, nnk);
            let x_na = (call core.int_add, (var x), na);
            let xna_nnk = (call core.int_add, x_na, nnk);
            let nnk_nk = (call core.int_add, nnk, nk);
            let wrap = (lam [_w: int_type]
                (call core.int_add, (call core.int_add, (var x), (var _w)), (call core.int_nonneg, (fst (var h)))));
            let s1 = (cong int_type, int_type, wrap, ny, n_ank,
                (cong int_type, int_type, (decl core.int_neg), (var y), a_nk, (sym int_type, a_nk, (var y), (snd (var h)))));
            let s3 = (cong int_type, int_type,
                (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_nonneg, (fst (var h))))),
                (call core.int_add, (var x), na_nnk), xna_nnk,
                (sym int_type, xna_nnk, (call core.int_add, (var x), na_nnk), (call int_add_assoc, (var x), na, nnk)));
            let congruence_proof_5 = (cong int_type, int_type,
                (lam [_w: int_type]
                    (call core.int_add, (call core.int_add, (var x), (call core.int_neg, (var a))), (var _w))),
                nnk_nk, (decl core.int_zero), (call int_add_neg_left, nk));
            (pair witness_nat,
                (trans_chain int_type, (call core.int_add, (call core.int_add, (var x), ny), nk),
                    [(call core.int_add, (call core.int_add, (var x), n_ank), nk), s1],
                    [(call core.int_add, (call core.int_add, (var x), na_nnk), nk), (cong int_type, int_type, wrap, n_ank, na_nnk, (call int_neg_add, (var a), nk))],
                    [(call core.int_add, xna_nnk, nk), s3],
                    [(call core.int_add, x_na, nnk_nk), (call int_add_assoc, x_na, nnk, nk)],
                    [(call core.int_add, x_na, (decl core.int_zero)), congruence_proof_5],
                    [x_na, (call int_add_zero_right, x_na)]))
        }
    }?;

    // 44. int_sub_antitone : Π(x a y : Int). int_lt a y -> int_lt (x - y) (x - a)
    let int_sub_antitone = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, a: int_type, y: int_type, h: (call core.int_lt, (var a), (var y))]
        => (call core.int_lt, (call core.int_sub, (var x), (var y)), (call core.int_sub, (var x), (var a)))
        := {
            let one = (decl core.int_one);
            let a1 = (call core.int_add, (var a), one);
            let xy = (call core.int_sub, (var x), (var y));
            let integer_difference_1 = (call core.int_sub, (var x), a1);
            let na = (call core.int_neg, (var a));
            let n1 = (call core.int_neg, one);
            let na_n1 = (call core.int_add, na, n1);
            let x_na = (call core.int_add, (var x), na);
            let xa1_1 = (call core.int_add, integer_difference_1, one);
            let xna_n1 = (call core.int_add, x_na, n1);
            let n1_1 = (call core.int_add, n1, one);
            let e1 = (cong int_type, int_type,
                (lam [_w: int_type]
                    (call core.int_add, (call core.int_add, (var x), (var _w)), (decl core.int_one))),
                (call core.int_neg, a1), na_n1, (call int_neg_add, (var a), one));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (decl core.int_one))),
                (call core.int_add, (var x), na_n1), xna_n1,
                (sym int_type, xna_n1, (call core.int_add, (var x), na_n1), (call int_add_assoc, (var x), na, n1)));
            let congruence_proof_4 = (cong int_type, int_type,
                (lam [_w: int_type]
                    (call core.int_add, (call core.int_add, (var x), (call core.int_neg, (var a))), (var _w))),
                n1_1, (decl core.int_zero), (call int_add_neg_left, one));
            (call int_le_subst_right, (call core.int_add, xy, one), xa1_1, x_na,
                (trans_chain int_type, xa1_1, [(call core.int_add, (call core.int_add, (var x), na_n1), one), e1],
                    [(call core.int_add, xna_n1, one), e2],
                    [(call core.int_add, x_na, n1_1), (call int_add_assoc, x_na, n1, one)],
                    [(call core.int_add, x_na, (decl core.int_zero)), congruence_proof_4],
                    [x_na, (call int_add_zero_right, x_na)]),
                (call int_add_monotone, xy, integer_difference_1, one, (call int_sub_le_antitone, (var x), a1, (var y), (var h))))
        }
    }?;

    // 45. int_sub_monotone_antitone : Π(a y z w : Int). a <= y -> w <= z -> (a - z) <= (y - w)
    let int_sub_monotone_antitone = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type, z: int_type, w: int_type]
        => {
            let result_type = (arrow (call core.int_le, (var w), (var z)),
                (call core.int_le, (call core.int_sub, (var a), (var z)), (call core.int_sub, (var y), (var w))));
            (arrow (call core.int_le, (var a), (var y)), result_type)
        }
        := (lam [h1: (call core.int_le, (var a), (var y)), h2: (call core.int_le, (var w), (var z))]
            (call int_le_trans, (call core.int_sub, (var a), (var z)), (call core.int_sub, (var y), (var z)),
                (call core.int_sub, (var y), (var w)),
                (call int_add_monotone, (var a), (var y), (call core.int_neg, (var z)), (var h1)),
                (call int_sub_le_antitone, (var y), (var w), (var z), (var h2))))
    }?;

    // 46. int_sub_cancel_add_left : Π(a y z : Int). (a + z) <= y -> a <= (y - z)
    let int_sub_cancel_add_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h: (call core.int_le, (call core.int_add, (var a), (var z)), (var y)),
        ]
        => (call core.int_le, (var a), (call core.int_sub, (var y), (var z)))
        := {
            let az = (call core.int_add, (var a), (var z));
            let nz = (call core.int_neg, (var z));
            let az_nz = (call core.int_add, az, nz);
            (call int_le_subst_left, az_nz, (var a), (call core.int_sub, (var y), (var z)),
                (sym int_type, (var a), az_nz, (call int_add_right_inv, (var a), (var z), az, (refl int_type, az))),
                (call int_add_monotone, az, (var y), nz, (var h)))
        }
    }?;

    // 47. int_sub_cancel_add_right : Π(a y z : Int). y <= (a + z) -> (y - z) <= a
    let int_sub_cancel_add_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h: (call core.int_le, (var y), (call core.int_add, (var a), (var z))),
        ]
        => (call core.int_le, (call core.int_sub, (var y), (var z)), (var a))
        := {
            let az = (call core.int_add, (var a), (var z));
            let nz = (call core.int_neg, (var z));
            let az_nz = (call core.int_add, az, nz);
            (call int_le_subst_right, (call core.int_sub, (var y), (var z)), az_nz, (var a),
                (sym int_type, (var a), az_nz, (call int_add_right_inv, (var a), (var z), az, (refl int_type, az))),
                (call int_add_monotone, (var y), az, nz, (var h)))
        }
    }?;

    // 48-52. Binary numeral laws
    let int_double_zero = define_term! { arena, declarations,
        (id (decl core.int), (call core.int_double, (decl core.int_zero)), (decl core.int_zero))
        := (refl (decl core.int), (decl core.int_zero))
    }?;

    let int_negate_zero = define_term! { arena, declarations,
        (id (decl core.int), (call core.int_neg, (decl core.int_zero)), (decl core.int_zero))
        := (refl (decl core.int), (decl core.int_zero))
    }?;

    // Helper: nat_add_succ_right : Π(a y : Nat). Id Nat (nat_add a (Succ y)) (Succ (nat_add a y))
    let nat_add_succ_right = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [a: nat_type, y: nat_type]
            (id nat_type, (call core.nat_add, (var a), (call core.nat_succ, (var y))),
                (call core.nat_succ, (call core.nat_add, (var a), (var y)))))
        := {
            let motive = (lam [a: nat_type]
                (pi [y: nat_type]
                    (id nat_type, (call core.nat_add, (var a), (call core.nat_succ, (var y))),
                        (call core.nat_succ, (call core.nat_add, (var a), (var y))))));
            let zero_case = (lam [y: nat_type] (refl nat_type, (call core.nat_succ, (var y))));
            let succ_case = (lam [m: nat_type] {
                let ih_ty = (pi [y: nat_type]
                    (id nat_type, (call core.nat_add, (var m), (call core.nat_succ, (var y))),
                        (call core.nat_succ, (call core.nat_add, (var m), (var y)))));
                (lam [ih: ih_ty, y: nat_type]
                    (cong nat_type, nat_type, (decl core.nat_succ), (call core.nat_add, (var m), (call core.nat_succ, (var y))),
                        (call core.nat_succ, (call core.nat_add, (var m), (var y))), (apply (var ih), (var y))))
            });
            (lam [a: nat_type] (apply nrec, motive, zero_case, succ_case, (var a)))
        }
    }?;

    // Helper: nat_double_eq_add : Π(k : Nat). Id Nat (nat_double k) (nat_add k k)
    let nat_double_eq_add = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: nat_type] (id nat_type, (call core.nat_double, (var k)), (call core.nat_add, (var k), (var k))))
        := {
            let motive = (lam [k: nat_type]
                (id nat_type, (call core.nat_double, (var k)), (call core.nat_add, (var k), (var k))));
            let nat_zero_term = (refl nat_type, (decl core.nat_zero));
            let succ_case = (lam [
                m: nat_type,
                ih: (id nat_type, (call core.nat_double, (var m)), (call core.nat_add, (var m), (var m))),
            ] {
                let dm = (call core.nat_double, (var m));
                let mm = (call core.nat_add, (var m), (var m));
                let sdm = (call core.nat_succ, dm);
                let smm = (call core.nat_succ, mm);
                let m_sm = (call core.nat_add, (var m), (call core.nat_succ, (var m)));
                (cong nat_type, nat_type, (decl core.nat_succ), sdm, m_sm,
                    (trans nat_type, sdm, smm, m_sm, (cong nat_type, nat_type, (decl core.nat_succ), dm, mm, (var ih)),
                        (sym nat_type, m_sm, smm, (call nat_add_succ_right, (var m), (var m)))))
            });
            (lam [k: nat_type] (apply nrec, motive, nat_zero_term, succ_case, (var k)))
        }
    }?;

    // int_double_eq_add : Π(x : Int). Id Int (int_double x) (int_add x x)
    let int_double_eq_add = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type] (id int_type, (call core.int_double, (var x)), (call core.int_add, (var x), (var x))))
        := {
            let imotive = (lam [x: int_type]
                (id int_type, (call core.int_double, (var x)), (call core.int_add, (var x), (var x))));
            let nonneg = (lam [k: nat_type] {
                let dk = (call core.nat_double, (var k));
                let kk = (call core.nat_add, (var k), (var k));
                let mid = (call core.int_nonneg, kk);
                let nk = (call core.int_nonneg, (var k));
                let rhs = (call core.int_add, nk, nk);
                (trans int_type, (call core.int_nonneg, dk), mid, rhs,
                    (cong nat_type, int_type, (decl core.int_nonneg), dk, kk, (call nat_double_eq_add, (var k))),
                    (sym int_type, rhs, mid, (call int_add_nonneg_add, (var k), (var k))))
            });
            let negsucc = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_negsucc, (var j));
                    (id int_type, (call core.int_double, nj), (call core.int_add, nj, nj))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_negsucc, (var m));
                    (lam [ih: (id int_type, (call core.int_double, nm), (call core.int_add, nm, nm))] {
                        let nm = (call core.int_negsucc, (var m));
                        let nsm = (call core.int_negsucc, (call core.nat_succ, (var m)));
                        let dm = (call core.int_double, nm);
                        let mm = (call core.int_add, nm, nm);
                        let nm_nsm = (call core.int_add, nm, nsm);
                        let m2 = (call core.int_pred, nm_nsm);
                        let rhs = (call core.int_add, nsm, nsm);
                        let e2 = (cong int_type, int_type, (decl core.int_pred), (call core.int_pred, mm), nm_nsm,
                            (sym int_type, nm_nsm, (call core.int_pred, mm), (call int_add_pred_right, nm, nm)));
                        (trans_chain int_type, (call core.int_pred, (call core.int_pred, dm)),
                            [(call core.int_pred, (call core.int_pred, mm)), (cong int_type, int_type, (lam [_w: int_type] (call core.int_pred, (call core.int_pred, (var _w)))), dm, mm,
                                    (var ih))],
                            [m2, e2], [rhs, (sym int_type, rhs, m2, (call int_add_pred_left, nm, nsm))])
                    })
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_neg_two)), succ_case, (var k))
            });
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // int_odd_eq_add : Π(x : Int). Id Int (int_odd x) (int_add (int_double x) int_one)
    let int_odd_eq_add = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (pi [x: int_type]
            (id int_type, (call core.int_odd, (var x)),
                (call core.int_add, (call core.int_double, (var x)), (decl core.int_one))))
        := {
            let imotive = (lam [x: int_type]
                (id int_type, (call core.int_odd, (var x)),
                    (call core.int_add, (call core.int_double, (var x)), (decl core.int_one))));
            let nonneg = (lam [k: (decl core.nat)]
                (refl int_type, (call core.int_nonneg, (call core.nat_succ, (call core.nat_double, (var k))))));
            let negsucc = (lam [k: (decl core.nat)] (refl int_type, (call core.int_negsucc, (call core.nat_double, (var k)))));
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // int_even_before_odd : Π(x : Int). int_lt (int_double x) (int_odd x)
    let int_even_before_odd = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [x: (decl core.int)]
            (call core.int_lt, (call core.int_double, (var x)), (call core.int_odd, (var x))))
        := (lam [x: int_type] {
            let ox = (call core.int_odd, (var x));
            let dx1 = (call core.int_add, (call core.int_double, (var x)), (decl core.int_one));
            (call int_eq_to_le, dx1, ox, (sym int_type, ox, dx1, (call int_odd_eq_add, (var x))))
        })
    }?;

    // int_odd_before_next_even : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_double y)
    let int_odd_before_next_even = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_lt, (var x), (var y))]
        => (call core.int_lt, (call core.int_odd, (var x)), (call core.int_double, (var y)))
        := {
            let one = (decl core.int_one);
            let x1 = (call core.int_add, (var x), one);
            let sum_x1 = (call core.int_add, x1, x1);
            let yy = (call core.int_add, (var y), (var y));
            let xx = (call core.int_add, (var x), (var x));
            let xx1 = (call core.int_add, xx, one);
            let left_goal = (call core.int_add, xx1, one);
            let x1_x = (call core.int_add, x1, (var x));
            let m1 = (call core.int_add, x1_x, one);
            let one_x = (call core.int_add, one, (var x));
            let x_x1 = (call core.int_add, (var x), x1);
            let lambda_term_1 = (lam [_w: int_type] (call core.int_add, (var _w), (decl core.int_one)));
            let lt_add = (call int_le_subst_left, sum_x1, left_goal, yy,
                (trans int_type, sum_x1, m1, left_goal, (sym int_type, m1, sum_x1, (call int_add_assoc, x1, (var x), one)),
                    (cong int_type, int_type, lambda_term_1, x1_x, xx1,
                        (trans_chain int_type, x1_x, [(call core.int_add, (var x), one_x), (call int_add_assoc, (var x), one, (var x))],
                            [x_x1, (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var x), (var _w))), one_x, x1,
                                    (call int_add_comm, one, (var x)))],
                            [xx1, (sym int_type, xx1, x_x1, (call int_add_assoc, (var x), (var x), one))]))),
                (call int_add_monotone_both, x1, (var y), x1, (var y), (var h), (var h)));
            let dx = (call core.int_double, (var x));
            let ox = (call core.int_odd, (var x));
            let dy = (call core.int_double, (var y));
            let xx1_eq_ox = (sym int_type, ox, xx1,
                (trans int_type, ox, (call core.int_add, dx, one), xx1, (call int_odd_eq_add, (var x)),
                    (cong int_type, int_type, lambda_term_1, dx, xx, (call int_double_eq_add, (var x)))));
            (call int_lt_subst_right, ox, yy, dy, (sym int_type, dy, yy, (call int_double_eq_add, (var y))),
                (call int_lt_subst_left, xx1, ox, yy, xx1_eq_ox, lt_add))
        }
    }?;

    // int_negate_order : Π(x y : Int). int_lt x y -> int_lt (int_neg y) (int_neg x)
    let int_negate_order = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_lt, (var x), (var y))]
        => (call core.int_lt, (call core.int_neg, (var y)), (call core.int_neg, (var x)))
        := {
            let int_zero_term = (decl core.int_zero);
            let sub_x = (call core.int_sub, int_zero_term, (var x));
            let ny = (call core.int_neg, (var y));
            let nx = (call core.int_neg, (var x));
            let s1 = (call int_lt_subst_left, (call core.int_sub, int_zero_term, (var y)), ny, sub_x, (call int_add_zero_left, ny),
                (call int_sub_antitone, int_zero_term, (var x), (var y), (var h)));
            (call int_lt_subst_right, ny, sub_x, nx, (call int_add_zero_left, nx), s1)
        }
    }?;

    // 53. int_divisor_case_split : Π(d : Int). (d <= -2) + (d = -1) + (d = 0) + (1 <= d)
    // Helper lemma: Π(k : Nat). Id Int (int_add (NegSucc (Succ k)) (NonNeg k)) (NegSucc (Succ Zero))
    let negsucc_succ_add_nat = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [k: (decl core.nat)]
            (id int_type,
                (call core.int_add, (call core.int_negsucc, (call core.nat_succ, (var k))), (call core.int_nonneg, (var k))),
                (decl core.int_neg_two)))
        := {
            let motive = (lam [k: nat_type]
                (id int_type,
                    (call core.int_add, (call core.int_negsucc, (call core.nat_succ, (var k))), (call core.int_nonneg, (var k))),
                    (decl core.int_neg_two)));
            let zero_case = (refl int_type, (decl core.int_neg_two));
            let succ_case = (lam [m: nat_type] {
                let ih_ty = (id int_type,
                    (call core.int_add, (call core.int_negsucc, (call core.nat_succ, (var m))), (call core.int_nonneg, (var m))),
                    (decl core.int_neg_two));
                (lam [ih: ih_ty] {
                    let sm = (call core.nat_succ, (var m));
                    let nsm = (call core.int_negsucc, sm);
                    let nm = (call core.int_nonneg, (var m));
                    let p_sm = (call core.int_nonneg, sm);
                    let nsm_psm = (call core.int_add, nsm, p_sm);
                    let nsm_nm = (call core.int_add, nsm, nm);
                    let s_nsm_nm = (call core.int_succ, nsm_nm);
                    (trans_chain int_type, (call core.int_add, (call core.int_negsucc, (call core.nat_succ, sm)), p_sm),
                        [(call core.int_pred, nsm_psm), (call int_add_pred_left, nsm, p_sm)],
                        [(call core.int_pred, s_nsm_nm), (cong int_type, int_type, (decl core.int_pred), nsm_psm, s_nsm_nm, (call int_add_succ_right, nsm, nm))],
                        [nsm_nm, (call int_pred_succ, nsm_nm)], [(decl core.int_neg_two), (var ih)])
                })
            });
            (lam [k: nat_type] (apply nrec, motive, zero_case, succ_case, (var k)))
        }
    }?;

    let int_divisor_case_split = define_term! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let nat_type = (decl core.nat);
            let irec = (decl_level core.int_rec, 0);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [d: int_type] {
                let mid = (tagged_sum (id int_type, (var d), (decl core.int_neg_one)),
                    (tagged_sum (id int_type, (var d), (decl core.int_zero)), (call core.int_le, (decl core.int_one), (var d))));
                (tagged_sum (call core.int_le, (var d), (decl core.int_neg_two)), mid)
            })
            := {
                let case_ty = (expr |builder: &Builder<'_>, divisor: TermHandle| kernel_term!(builder, {
        let mid = (tagged_sum (id int_type, divisor, (decl core.int_neg_one)),
            (tagged_sum (id int_type, divisor, (decl core.int_zero)), (call core.int_le, (decl core.int_one), divisor)));
        (tagged_sum (call core.int_le, divisor, (decl core.int_neg_two)), mid)
    }));
                let imotive = (lam [d: int_type] { let divisor = (var d); (expr case_ty(builder, divisor)) });
                let nonneg = (lam [k: nat_type] {
                    let nmotive = (lam [j: nat_type] { let nj = (call core.int_nonneg, (var j)); (expr case_ty(builder, nj)) });
                    let z_case = {
                        let iz = (decl core.int_zero);
                        let target = (expr case_ty(builder, iz));
                        (ascribe target, (pair (two_one), (pair (two_one), (pair (two_zero), (refl int_type, iz)))))
                    };
                    let s_case = (lam [m: nat_type] {
                        let nm = (call core.int_nonneg, (var m));
                        let ih_ty = (expr case_ty(builder, nm));
                        (lam [_ih: ih_ty] {
                            let nsm = (call core.int_nonneg, (call core.nat_succ, (var m)));
                            let t1 = (two_one);
                            let target = (expr case_ty(builder, nsm));
                            (ascribe target,
                                (pair t1,
                                    (pair t1,
                                        (pair t1, (pair (var m), (call int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var m)))))))
                        })
                    });
                    (apply nrec, nmotive, z_case, s_case, (var k))
                });
                let negsucc = (lam [k: nat_type] {
                    let nmotive = (lam [j: nat_type] { let nj = (call core.int_negsucc, (var j)); (expr case_ty(builder, nj)) });
                    let z_case = {
                        let m1 = (decl core.int_neg_one);
                        let target = (expr case_ty(builder, m1));
                        (ascribe target, (pair (two_one), (pair (two_zero), (refl int_type, m1))))
                    };
                    let s_case = (lam [m: nat_type] {
                        let nm = (call core.int_negsucc, (var m));
                        let ih_ty = (expr case_ty(builder, nm));
                        (lam [_ih: ih_ty] {
                            let nsm = (call core.int_negsucc, (call core.nat_succ, (var m)));
                            let target = (expr case_ty(builder, nsm));
                            (ascribe target, (pair (two_zero), (pair (var m), (call negsucc_succ_add_nat, (var m)))))
                        })
                    });
                    (apply nrec, nmotive, z_case, s_case, (var k))
                });
                (lam [d: int_type] (apply irec, imotive, nonneg, negsucc, (var d)))
            }
        }?;

    // Compact single-step binary numeral order lemmas checked once in the
    // frozen prefix so binary literal order proofs need one application per bit
    // instead of chained transitivity steps.
    // int_zero_lt_one : int_lt int_zero (int_odd int_zero)
    let int_zero_lt_one = define_term! { arena, declarations,
        let zero = (decl core.int_zero);
        (call core.int_lt, (decl core.int_zero), (call core.int_odd, (decl core.int_zero)))
        := (call int_lt_subst_left, (call core.int_double, zero), zero, (call core.int_odd, zero), (decl int_double_zero),
            (call int_even_before_odd, zero))
    }?;

    // int_pos_double : Π(x : Int). int_lt 0 x -> int_lt 0 (int_double x)
    let int_pos_double = define_theorem! { arena, declarations,
        [x: (decl core.int), h: (call core.int_lt, (decl core.int_zero), (var x))]
        => (call core.int_lt, (decl core.int_zero), (call core.int_double, (var x)))
        := {
            let zero = (decl core.int_zero);
            (call int_lt_trans, zero, (call core.int_odd, zero), (call core.int_double, (var x)), (decl int_zero_lt_one),
                (call int_odd_before_next_even, zero, (var x), (var h)))
        }
    }?;

    // int_pos_odd : Π(x : Int). int_lt 0 x -> int_lt 0 (int_odd x)
    let int_pos_odd = define_theorem! { arena, declarations,
        [x: (decl core.int), h: (call core.int_lt, (decl core.int_zero), (var x))]
        => (call core.int_lt, (decl core.int_zero), (call core.int_odd, (var x)))
        := (call int_lt_trans, (decl core.int_zero), (call core.int_double, (var x)), (call core.int_odd, (var x)),
            (call int_pos_double, (var x), (var h)), (call int_even_before_odd, (var x)))
    }?;

    // int_double_before_double : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_double y)
    let int_double_before_double = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_lt, (var x), (var y))]
        => (call core.int_lt, (call core.int_double, (var x)), (call core.int_double, (var y)))
        := (call int_lt_trans, (call core.int_double, (var x)), (call core.int_odd, (var x)),
            (call core.int_double, (var y)), (call int_even_before_odd, (var x)),
            (call int_odd_before_next_even, (var x), (var y), (var h)))
    }?;

    // int_double_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_double x) (int_odd y)
    let int_double_before_odd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_lt, (var x), (var y))]
        => (call core.int_lt, (call core.int_double, (var x)), (call core.int_odd, (var y)))
        := (call int_lt_trans, (call core.int_double, (var x)), (call core.int_double, (var y)),
            (call core.int_odd, (var y)), (call int_double_before_double, (var x), (var y), (var h)),
            (call int_even_before_odd, (var y)))
    }?;

    // int_odd_before_odd : Π(x y : Int). int_lt x y -> int_lt (int_odd x) (int_odd y)
    let int_odd_before_odd = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type, y: int_type, h: (call core.int_lt, (var x), (var y))]
        => (call core.int_lt, (call core.int_odd, (var x)), (call core.int_odd, (var y)))
        := (call int_lt_trans, (call core.int_odd, (var x)), (call core.int_double, (var y)), (call core.int_odd, (var y)),
            (call int_odd_before_next_even, (var x), (var y), (var h)), (call int_even_before_odd, (var y)))
    }?;

    let int_eq_sym_to_le = define_theorem! { arena, declarations,
        let integer = (decl core.int);
        [left: integer, right: integer, proof: (id integer, (var right), (var left))]
        => (call core.int_le, (var left), (var right))
        := (call int_eq_to_le, (var left), (var right),
            (call core.int_eq_sym, (var right), (var left), (var proof)))
    }?;

    // Reverse substitution consumes replacement = original. Both-endpoint
    // substitution composes the existing forward laws in left-to-right order.
    let mut substitutions = |relation, subst_left, subst_right| {
        let reverse_left = define_theorem! { arena, declarations,
            let integer = (decl core.int);
            [left: integer, replacement: integer, right: integer,
             change: (id integer, (var replacement), (var left)),
             proof: (call relation, (var left), (var right))]
            => (call relation, (var replacement), (var right))
            := (call subst_left, (var left), (var replacement), (var right),
                (call core.int_eq_sym, (var replacement), (var left), (var change)), (var proof))
        }?;
        let reverse_right = define_theorem! { arena, declarations,
            let integer = (decl core.int);
            [left: integer, right: integer, replacement: integer,
             change: (id integer, (var replacement), (var right)),
             proof: (call relation, (var left), (var right))]
            => (call relation, (var left), (var replacement))
            := (call subst_right, (var left), (var right), (var replacement),
                (call core.int_eq_sym, (var replacement), (var right), (var change)), (var proof))
        }?;
        let both = define_theorem! { arena, declarations,
            let integer = (decl core.int);
            [left: integer, right: integer, new_left: integer, new_right: integer,
             first: (id integer, (var left), (var new_left)), second: (id integer, (var right), (var new_right)),
             proof: (call relation, (var left), (var right))]
            => (call relation, (var new_left), (var new_right))
            := (call subst_right, (var new_left), (var right), (var new_right), (var second),
                (call subst_left, (var left), (var new_left), (var right), (var first), (var proof)))
        }?;
        Some((reverse_left, reverse_right, both))
    };
    let (int_le_subst_left_rev, int_le_subst_right_rev, int_le_subst_both) =
        substitutions(core.int_le, int_le_subst_left, int_le_subst_right)?;
    let (int_lt_subst_left_rev, int_lt_subst_right_rev, int_lt_subst_both) =
        substitutions(core.int_lt, int_lt_subst_left, int_lt_subst_right)?;

    // smaller < larger implies low < high when low = base - larger and high = base - smaller.
    let int_sub_antitone_eq = define_theorem! { arena, declarations,
        let integer = (decl core.int);
        [base: integer, smaller: integer, larger: integer, low: integer, high: integer,
         low_eq: (id integer, (var low), (call core.int_sub, (var base), (var larger))),
         high_eq: (id integer, (var high), (call core.int_sub, (var base), (var smaller))),
         ordered: (call core.int_lt, (var smaller), (var larger))]
        => (call core.int_lt, (var low), (var high))
        := {
            let lower = (call core.int_sub, (var base), (var larger));
            let upper = (call core.int_sub, (var base), (var smaller));
            (call int_lt_subst_right_rev, (var low), upper, (var high), (var high_eq),
                (call int_lt_subst_left_rev, lower, (var low), upper, (var low_eq),
                    (call int_sub_antitone, (var base), (var smaller), (var larger), (var ordered))))
        }
    }?;
    let int_sub_order = define_theorem! { arena, declarations,
        let integer = (decl core.int);
        let zero = (decl core.int_zero);
        [base: integer, delta: integer, difference: integer,
         equation: (id integer, (var difference), (call core.int_sub, (var base), (var delta))),
         positive: (call core.int_lt, zero, (var delta))]
        => (call core.int_lt, (var difference), (var base))
        := (call int_sub_antitone_eq, (var base), zero, (var delta), (var difference), (var base),
            (var equation), (call core.int_eq_sym, (call core.int_sub, (var base), zero), (var base),
                (call int_sub_zero, (var base))), (var positive))
    }?;
    let int_add_order = define_theorem! { arena, declarations,
        let integer = (decl core.int);
        [base: integer, delta: integer, sum: integer,
         equation: (id integer, (var sum), (call core.int_add, (var base), (var delta))),
         positive: (call core.int_lt, (decl core.int_zero), (var delta))]
        => (call core.int_lt, (var base), (var sum))
        := (call int_lt_subst_right_rev, (var base), (call core.int_add, (var base), (var delta)),
            (var sum), (var equation),
            (call int_add_monotone_both, (var base), (var base), (decl core.int_one), (var delta),
                (call int_le_refl, (var base)), (var positive)))
    }?;

    let chains = core.numerals;
    let byte_pos_start = u32::try_from(declarations.len()).ok()?;
    for byte in 1..=255 {
        let numeral = chains.byte_start + byte;
        let builder = Builder::new(arena);
        let goal = builder.app2(core.int_lt, builder.c0(core.int_zero), builder.c0(numeral));
        let proof = if byte == 1 {
            builder.c0(int_zero_lt_one)
        } else {
            let half = byte >> 1;
            let step = if byte & 1 == 0 {
                int_pos_double
            } else {
                int_pos_odd
            };
            builder.app2(
                step,
                builder.c0(chains.byte_start + half),
                builder.c0(byte_pos_start + half - 1),
            )
        };
        push_checked_definition(declarations, goal, proof)?;
    }
    let int_pos_append_byte_start = u32::try_from(declarations.len()).ok()?;
    for byte in 0..=255 {
        let append = chains.append_byte_start + byte;
        define_theorem! { arena, declarations, |builder|
            let zero = (decl core.int_zero);
            [high: (decl core.int), positive: (call core.int_lt, zero, (var high))]
            => (call core.int_lt, zero, (call append, (var high)))
            := (expr {
                let mut value = builder.var("high");
                let mut proof = builder.var("positive");
                for bit in (0..8).rev() {
                    let (step, law) = if byte & (1 << bit) == 0 {
                        (core.int_double, int_pos_double)
                    } else {
                        (core.int_odd, int_pos_odd)
                    };
                    proof = builder.app2(law, value, proof);
                    value = builder.app1(step, value);
                }
                proof
            })
        }?;
    }

    Some(IntegerOrderLaws {
        int_eq_sym_to_le,
        int_le_subst_left_rev,
        int_le_subst_right_rev,
        int_le_subst_both,
        int_lt_subst_left_rev,
        int_lt_subst_right_rev,
        int_lt_subst_both,
        int_sub_order,
        int_add_order,
        int_sub_antitone_eq,
        byte_pos_start,
        int_pos_append_byte_start,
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
        int_le_refl,
        int_eq_to_le,
        int_lt_to_le,
        int_le_trans,
        int_lt_trans,
        int_lt_le_trans,
        int_le_lt_trans,
        int_le_subst_left,
        int_le_subst_right,
        int_lt_subst_left,
        int_lt_subst_right,
        int_lt_irrefl,
        int_le_antisym,
        int_lt_to_add_one_le,
        int_add_one_le_to_lt,
        int_add_monotone,
        int_add_monotone_both,
        int_sub_le_antitone,
        int_sub_antitone,
        int_sub_monotone_antitone,
        int_sub_cancel_add_left,
        int_sub_cancel_add_right,
        int_double_zero,
        int_negate_zero,
        int_double_eq_add,
        int_odd_eq_add,
        int_even_before_odd,
        int_odd_before_next_even,
        int_zero_lt_one,
        int_pos_double,
        int_pos_odd,
        int_double_before_double,
        int_double_before_odd,
        int_odd_before_odd,
        int_negate_order,
        int_divisor_case_split,
    })
}

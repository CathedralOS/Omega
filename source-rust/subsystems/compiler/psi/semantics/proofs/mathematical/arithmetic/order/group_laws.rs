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
    let int_succ_pred = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type] (id int_type, (call core.int_succ, (call core.int_pred, (var x))), (var x)))
        := {
            let imotive = (lam [y: int_type] (id int_type, (call core.int_succ, (call core.int_pred, (var y))), (var y)));
            let nonneg = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    (id int_type, (call core.int_succ, (call core.int_pred, nj)), nj)
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_nonneg, (var m));
                    (lam [_ih: (id int_type, (call core.int_succ, (call core.int_pred, nm)), nm)]
                        (refl int_type, (call core.int_nonneg, (call core.nat_succ, (var m)))))
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_zero)), succ_case, (var k))
            });
            let negsucc = (lam [k: nat_type] (refl int_type, (call core.int_negsucc, (var k))));
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 2. int_pred_succ : Π(x : Int). Id Int (int_pred (int_succ x)) x
    let int_pred_succ = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type] (id int_type, (call core.int_pred, (call core.int_succ, (var x))), (var x)))
        := {
            let imotive = (lam [y: int_type] (id int_type, (call core.int_pred, (call core.int_succ, (var y))), (var y)));
            let nonneg = (lam [k: nat_type] (refl int_type, (call core.int_nonneg, (var k))));
            let negsucc = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_negsucc, (var j));
                    (id int_type, (call core.int_pred, (call core.int_succ, nj)), nj)
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_negsucc, (var m));
                    (lam [_ih: (id int_type, (call core.int_pred, (call core.int_succ, nm)), nm)]
                        (refl int_type, (call core.int_negsucc, (call core.nat_succ, (var m)))))
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_neg_one)), succ_case, (var k))
            });
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 3. int_step_ind : Π(P : Int -> Type 0). P 0 -> (Π x. P x -> P (succ x)) -> (Π x. P x -> P (pred x)) -> Π x. P x
    let int_step_ind = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [P: (arrow int_type, (type_sort 0))]
        => {
            let function_type_1 = (arrow
                (pi [x: int_type]
                    (arrow (apply (var P), (var x)), (apply (var P), (call core.int_pred, (var x))))),
                (pi [x: int_type] (apply (var P), (var x))));
            (arrow (apply (var P), (decl core.int_zero)),
                (pi [x: int_type]
                    (arrow (apply (var P), (var x)), (apply (var P), (call core.int_succ, (var x))))),
                function_type_1)
        }
        := (lam [
            h0: (apply (var P), (decl core.int_zero)),
            hs: (pi [x: int_type] (arrow (apply (var P), (var x)), (apply (var P), (call core.int_succ, (var x))))),
            hp: (pi [x: int_type] (arrow (apply (var P), (var x)), (apply (var P), (call core.int_pred, (var x))))),
            x: int_type,
        ] {
            let nonneg = (lam [k: nat_type] {
                let ns = (lam [m: nat_type, ih: (apply (var P), (call core.int_nonneg, (var m)))]
                    (apply (var hs), (call core.int_nonneg, (var m)), (var ih)));
                (apply nrec, (lam [j: nat_type] (apply (var P), (call core.int_nonneg, (var j)))), (var h0), ns, (var k))
            });
            let negsucc = (lam [k: nat_type] {
                let ns = (lam [m: nat_type, ih: (apply (var P), (call core.int_negsucc, (var m)))]
                    (apply (var hp), (call core.int_negsucc, (var m)), (var ih)));
                (apply nrec, (lam [j: nat_type] (apply (var P), (call core.int_negsucc, (var j)))),
                    (apply (var hp), (decl core.int_zero), (var h0)), ns, (var k))
            });
            (apply irec, (var P), nonneg, negsucc, (var x))
        })
    }?;

    // 4. int_add_zero_right : Π(a : Int). Id Int (int_add a int_zero) a
    let int_add_zero_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => (id int_type, (call core.int_add, (var a), (decl core.int_zero)), (var a))
        := (refl int_type, (var a))
    }?;

    // 5. int_add_succ_right : Π(a y : Int). Id Int (int_add a (int_succ y)) (int_succ (int_add a y))
    let int_add_succ_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_add, (var a), (call core.int_succ, (var y))),
            (call core.int_succ, (call core.int_add, (var a), (var y))))
        := {
            let imotive = (lam [z: int_type]
                (id int_type, (call core.int_add, (var a), (call core.int_succ, (var z))),
                    (call core.int_succ, (call core.int_add, (var a), (var z)))));
            let negsucc = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_negsucc, (var j));
                    (id int_type, (call core.int_add, (var a), (call core.int_succ, nj)),
                        (call core.int_succ, (call core.int_add, (var a), nj)))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_negsucc, (var m));
                    let ih_ty = (id int_type, (call core.int_add, (var a), (call core.int_succ, nm)),
                        (call core.int_succ, (call core.int_add, (var a), nm)));
                    (lam [_ih: ih_ty] {
                        let psub = (call core.int_pred, (call core.int_sub_nat, (var a), (var m)));
                        (sym int_type, (call core.int_succ, (call core.int_pred, psub)), psub, (call int_succ_pred, psub))
                    })
                });
                (apply nrec, nmotive,
                    (sym int_type, (call core.int_succ, (call core.int_pred, (var a))), (var a), (call int_succ_pred, (var a))),
                    succ_case, (var k))
            });
            (apply irec, imotive,
                (lam [k: nat_type]
                    (refl int_type, (call core.int_succ, (call core.int_add_nat, (var a), (var k))))),
                negsucc, (var y))
        }
    }?;

    // 6. int_add_pred_right : Π(a y : Int). Id Int (int_add a (int_pred y)) (int_pred (int_add a y))
    let int_add_pred_right = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_add, (var a), (call core.int_pred, (var y))),
            (call core.int_pred, (call core.int_add, (var a), (var y))))
        := {
            let imotive = (lam [z: int_type]
                (id int_type, (call core.int_add, (var a), (call core.int_pred, (var z))),
                    (call core.int_pred, (call core.int_add, (var a), (var z)))));
            let nonneg = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    (id int_type, (call core.int_add, (var a), (call core.int_pred, nj)),
                        (call core.int_pred, (call core.int_add, (var a), nj)))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_nonneg, (var m));
                    let ih_ty = (id int_type, (call core.int_add, (var a), (call core.int_pred, nm)),
                        (call core.int_pred, (call core.int_add, (var a), nm)));
                    (lam [_ih: ih_ty] {
                        let am = (call core.int_add_nat, (var a), (var m));
                        (sym int_type, (call core.int_pred, (call core.int_succ, am)), am, (call int_pred_succ, am))
                    })
                });
                (apply nrec, nmotive, (refl int_type, (call core.int_pred, (var a))), succ_case, (var k))
            });
            let negsucc = (lam [k: nat_type]
                (refl int_type, (call core.int_pred, (call core.int_pred, (call core.int_sub_nat, (var a), (var k))))));
            (apply irec, imotive, nonneg, negsucc, (var y))
        }
    }?;

    // 7. int_add_zero_left : Π(y : Int). Id Int (int_add int_zero y) y
    let int_add_zero_left = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [y: int_type] (id int_type, (call core.int_add, (decl core.int_zero), (var y)), (var y)))
        := {
            let hs = (lam [x: int_type, ih: (id int_type, (call core.int_add, (decl core.int_zero), (var x)), (var x))] {
                let int_zero_term = (decl core.int_zero);
                let sx = (call core.int_succ, (var x));
                let zx = (call core.int_add, int_zero_term, (var x));
                (trans int_type, (call core.int_add, int_zero_term, sx), (call core.int_succ, zx), sx,
                    (call int_add_succ_right, int_zero_term, (var x)),
                    (cong int_type, int_type, (decl core.int_succ), zx, (var x), (var ih)))
            });
            let hp = (lam [x: int_type, ih: (id int_type, (call core.int_add, (decl core.int_zero), (var x)), (var x))] {
                let int_zero_term = (decl core.int_zero);
                let px = (call core.int_pred, (var x));
                let zx = (call core.int_add, int_zero_term, (var x));
                (trans int_type, (call core.int_add, int_zero_term, px), (call core.int_pred, zx), px,
                    (call int_add_pred_right, int_zero_term, (var x)),
                    (cong int_type, int_type, (decl core.int_pred), zx, (var x), (var ih)))
            });
            (call int_step_ind,
                (lam [y: int_type] (id int_type, (call core.int_add, (decl core.int_zero), (var y)), (var y))),
                (refl int_type, (decl core.int_zero)), hs, hp)
        }
    }?;

    // 8. int_add_succ_left : Π(a y : Int). Id Int (int_add (int_succ a) y) (int_succ (int_add a y))
    let int_add_succ_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl int_step_ind);
        [a: int_type]
        => (pi [y: int_type]
            (id int_type, (call core.int_add, (call core.int_succ, (var a)), (var y)),
                (call core.int_succ, (call core.int_add, (var a), (var y)))))
        := {
            let motive = (lam [y: int_type]
                (id int_type, (call core.int_add, (call core.int_succ, (var a)), (var y)),
                    (call core.int_succ, (call core.int_add, (var a), (var y)))));
            let hs = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_add, (call core.int_succ, (var a)), (var x)),
                    (call core.int_succ, (call core.int_add, (var a), (var x))));
                (lam [ih: ih_ty] {
                    let sa = (call core.int_succ, (var a));
                    let sx = (call core.int_succ, (var x));
                    let sax = (call core.int_add, sa, (var x));
                    let s_ax = (call core.int_succ, (call core.int_add, (var a), (var x)));
                    let asx = (call core.int_add, (var a), sx);
                    let e3 = (cong int_type, int_type, (decl core.int_succ), s_ax, asx,
                        (sym int_type, asx, s_ax, (call int_add_succ_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_add, sa, sx),
                        [(call core.int_succ, sax), (call int_add_succ_right, sa, (var x))],
                        [(call core.int_succ, s_ax), (cong int_type, int_type, (decl core.int_succ), sax, s_ax, (var ih))],
                        [(call core.int_succ, asx), e3])
                })
            });
            let hp = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_add, (call core.int_succ, (var a)), (var x)),
                    (call core.int_succ, (call core.int_add, (var a), (var x))));
                (lam [ih: ih_ty] {
                    let sa = (call core.int_succ, (var a));
                    let px = (call core.int_pred, (var x));
                    let sax = (call core.int_add, sa, (var x));
                    let ax = (call core.int_add, (var a), (var x));
                    let s_ax = (call core.int_succ, ax);
                    let p_ax = (call core.int_pred, ax);
                    let sp_ax = (call core.int_succ, p_ax);
                    let apx = (call core.int_add, (var a), px);
                    let congruence_proof_5 = (cong int_type, int_type, (decl core.int_succ), p_ax, apx,
                        (sym int_type, apx, p_ax, (call int_add_pred_right, (var a), (var x))));
                    (trans_chain int_type, (call core.int_add, sa, px),
                        [(call core.int_pred, sax), (call int_add_pred_right, sa, (var x))],
                        [(call core.int_pred, s_ax), (cong int_type, int_type, (decl core.int_pred), sax, s_ax, (var ih))],
                        [ax, (call int_pred_succ, ax)],
                        [sp_ax, (sym int_type, sp_ax, ax, (call int_succ_pred, ax))],
                        [(call core.int_succ, apx), congruence_proof_5])
                })
            });
            (apply ind, motive, (refl int_type, (call core.int_succ, (var a))), hs, hp)
        }
    }?;

    // 9. int_add_pred_left : Π(a y : Int). Id Int (int_add (int_pred a) y) (int_pred (int_add a y))
    let int_add_pred_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_add, (call core.int_pred, (var a)), (var y)),
            (call core.int_pred, (call core.int_add, (var a), (var y))))
        := {
            let pa = (call core.int_pred, (var a));
            let spa = (call core.int_succ, pa);
            let pay = (call core.int_add, pa, (var y));
            let spay = (call core.int_succ, pay);
            let pspay = (call core.int_pred, spay);
            let spay2 = (call core.int_add, spa, (var y));
            let e2 = (cong int_type, int_type, (decl core.int_pred), spay, spay2,
                (sym int_type, spay2, spay, (call int_add_succ_left, pa, (var y))));
            let e3 = (cong int_type, int_type, (lam [_z: int_type] (call core.int_pred, (call core.int_add, (var _z), (var y)))), spa,
                (var a), (call int_succ_pred, (var a)));
            (trans_chain int_type, pay, [pspay, (sym int_type, pspay, pay, (call int_pred_succ, pay))],
                [(call core.int_pred, spay2), e2],
                [(call core.int_pred, (call core.int_add, (var a), (var y))), e3])
        }
    }?;

    // 10. int_add_comm : Π(a y : Int). Id Int (int_add a y) (int_add y a)
    let int_add_comm = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl int_step_ind);
        [a: int_type]
        => (pi [y: int_type]
            (id int_type, (call core.int_add, (var a), (var y)), (call core.int_add, (var y), (var a))))
        := {
            let hs = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_add, (var a), (var x)), (call core.int_add, (var x), (var a))),
            ] {
                let sx = (call core.int_succ, (var x));
                let ax = (call core.int_add, (var a), (var x));
                let xa = (call core.int_add, (var x), (var a));
                let sxa = (call core.int_succ, xa);
                let sxa2 = (call core.int_add, sx, (var a));
                (trans_chain int_type, (call core.int_add, (var a), sx),
                    [(call core.int_succ, ax), (call int_add_succ_right, (var a), (var x))],
                    [sxa, (cong int_type, int_type, (decl core.int_succ), ax, xa, (var ih))],
                    [sxa2, (sym int_type, sxa2, sxa, (call int_add_succ_left, (var x), (var a)))])
            });
            let hp = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_add, (var a), (var x)), (call core.int_add, (var x), (var a))),
            ] {
                let px = (call core.int_pred, (var x));
                let ax = (call core.int_add, (var a), (var x));
                let xa = (call core.int_add, (var x), (var a));
                let pxa = (call core.int_pred, xa);
                let pxa2 = (call core.int_add, px, (var a));
                (trans_chain int_type, (call core.int_add, (var a), px),
                    [(call core.int_pred, ax), (call int_add_pred_right, (var a), (var x))],
                    [pxa, (cong int_type, int_type, (decl core.int_pred), ax, xa, (var ih))],
                    [pxa2, (sym int_type, pxa2, pxa, (call int_add_pred_left, (var x), (var a)))])
            });
            (apply ind,
                (lam [y: int_type]
                    (id int_type, (call core.int_add, (var a), (var y)), (call core.int_add, (var y), (var a)))),
                (sym int_type, (call core.int_add, (decl core.int_zero), (var a)), (var a), (call int_add_zero_left, (var a))),
                hs, hp)
        }
    }?;

    // 11. int_add_assoc : Π(a y z : Int). Id Int (int_add (int_add a y) z) (int_add a (int_add y z))
    let int_add_assoc = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl int_step_ind);
        [a: int_type, y: int_type]
        => (pi [z: int_type]
            (id int_type, (call core.int_add, (call core.int_add, (var a), (var y)), (var z)),
                (call core.int_add, (var a), (call core.int_add, (var y), (var z)))))
        := {
            let motive = (lam [z: int_type]
                (id int_type, (call core.int_add, (call core.int_add, (var a), (var y)), (var z)),
                    (call core.int_add, (var a), (call core.int_add, (var y), (var z)))));
            let hs = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_add, (call core.int_add, (var a), (var y)), (var x)),
                    (call core.int_add, (var a), (call core.int_add, (var y), (var x))));
                (lam [ih: ih_ty] {
                    let sx = (call core.int_succ, (var x));
                    let ay = (call core.int_add, (var a), (var y));
                    let ay_x = (call core.int_add, ay, (var x));
                    let yx = (call core.int_add, (var y), (var x));
                    let a_yx = (call core.int_add, (var a), yx);
                    let s_a_yx = (call core.int_succ, a_yx);
                    let syx = (call core.int_succ, yx);
                    let a_syx = (call core.int_add, (var a), syx);
                    let ysx = (call core.int_add, (var y), sx);
                    let e4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), syx, ysx,
                        (sym int_type, ysx, syx, (call int_add_succ_right, (var y), (var x))));
                    (trans_chain int_type, (call core.int_add, ay, sx),
                        [(call core.int_succ, ay_x), (call int_add_succ_right, ay, (var x))],
                        [s_a_yx, (cong int_type, int_type, (decl core.int_succ), ay_x, a_yx, (var ih))],
                        [a_syx, (sym int_type, a_syx, s_a_yx, (call int_add_succ_right, (var a), yx))],
                        [(call core.int_add, (var a), ysx), e4])
                })
            });
            let hp = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_add, (call core.int_add, (var a), (var y)), (var x)),
                    (call core.int_add, (var a), (call core.int_add, (var y), (var x))));
                (lam [ih: ih_ty] {
                    let px = (call core.int_pred, (var x));
                    let ay = (call core.int_add, (var a), (var y));
                    let ay_x = (call core.int_add, ay, (var x));
                    let yx = (call core.int_add, (var y), (var x));
                    let a_yx = (call core.int_add, (var a), yx);
                    let p_a_yx = (call core.int_pred, a_yx);
                    let pyx = (call core.int_pred, yx);
                    let a_pyx = (call core.int_add, (var a), pyx);
                    let ypx = (call core.int_add, (var y), px);
                    let e4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), pyx, ypx,
                        (sym int_type, ypx, pyx, (call int_add_pred_right, (var y), (var x))));
                    (trans_chain int_type, (call core.int_add, ay, px),
                        [(call core.int_pred, ay_x), (call int_add_pred_right, ay, (var x))],
                        [p_a_yx, (cong int_type, int_type, (decl core.int_pred), ay_x, a_yx, (var ih))],
                        [a_pyx, (sym int_type, a_pyx, p_a_yx, (call int_add_pred_right, (var a), yx))],
                        [(call core.int_add, (var a), ypx), e4])
                })
            });
            (apply ind, motive, (refl int_type, (call core.int_add, (var a), (var y))), hs, hp)
        }
    }?;

    // 12. int_neg_succ : Π(x : Int). Id Int (int_neg (int_succ x)) (int_pred (int_neg x))
    let int_neg_succ = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type]
            (id int_type, (call core.int_neg, (call core.int_succ, (var x))),
                (call core.int_pred, (call core.int_neg, (var x)))))
        := {
            let imotive = (lam [y: int_type]
                (id int_type, (call core.int_neg, (call core.int_succ, (var y))),
                    (call core.int_pred, (call core.int_neg, (var y)))));
            let nonneg = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    (id int_type, (call core.int_neg, (call core.int_succ, nj)), (call core.int_pred, (call core.int_neg, nj)))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_nonneg, (var m));
                    (lam [
                        _ih: (id int_type, (call core.int_neg, (call core.int_succ, nm)), (call core.int_pred, (call core.int_neg, nm))),
                    ]
                        (refl int_type, (call core.int_negsucc, (call core.nat_succ, (var m)))))
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_neg_one)), succ_case, (var k))
            });
            let negsucc = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_negsucc, (var j));
                    (id int_type, (call core.int_neg, (call core.int_succ, nj)), (call core.int_pred, (call core.int_neg, nj)))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_negsucc, (var m));
                    (lam [
                        _ih: (id int_type, (call core.int_neg, (call core.int_succ, nm)), (call core.int_pred, (call core.int_neg, nm))),
                    ]
                        (refl int_type, (call core.int_nonneg, (call core.nat_succ, (var m)))))
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_zero)), succ_case, (var k))
            });
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 13. int_neg_pred : Π(x : Int). Id Int (int_neg (int_pred x)) (int_succ (int_neg x))
    let int_neg_pred = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type]
            (id int_type, (call core.int_neg, (call core.int_pred, (var x))),
                (call core.int_succ, (call core.int_neg, (var x)))))
        := {
            let imotive = (lam [y: int_type]
                (id int_type, (call core.int_neg, (call core.int_pred, (var y))),
                    (call core.int_succ, (call core.int_neg, (var y)))));
            let nonneg = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    (id int_type, (call core.int_neg, (call core.int_pred, nj)), (call core.int_succ, (call core.int_neg, nj)))
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_nonneg, (var m));
                    (lam [
                        _ih: (id int_type, (call core.int_neg, (call core.int_pred, nm)), (call core.int_succ, (call core.int_neg, nm))),
                    ] {
                        let nmotive2 = (lam [r: nat_type]
                            (id int_type, (call core.int_neg, (call core.int_nonneg, (var r))),
                                (call core.int_succ, (call core.int_negsucc, (var r)))));
                        let lambda_term_2 = (lam [q: nat_type] {
                            let equality_type_2 = (id int_type, (call core.int_neg, (call core.int_nonneg, (var q))),
                                (call core.int_succ, (call core.int_negsucc, (var q))));
                            (lam [_ih2: equality_type_2] (refl int_type, (call core.int_negsucc, (var q))))
                        });
                        (apply nrec, nmotive2, (refl int_type, (decl core.int_zero)), lambda_term_2, (var m))
                    })
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_one)), succ_case, (var k))
            });
            let negsucc = (lam [k: nat_type]
                (refl int_type, (call core.int_nonneg, (call core.nat_succ, (call core.nat_succ, (var k))))));
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 14. int_neg_neg : Π(x : Int). Id Int (int_neg (int_neg x)) x
    let int_neg_neg = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        let nrec = (decl_level core.nat_rec, 0);
        (pi [x: int_type] (id int_type, (call core.int_neg, (call core.int_neg, (var x))), (var x)))
        := {
            let imotive = (lam [y: int_type] (id int_type, (call core.int_neg, (call core.int_neg, (var y))), (var y)));
            let nonneg = (lam [k: nat_type] {
                let nmotive = (lam [j: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    (id int_type, (call core.int_neg, (call core.int_neg, nj)), nj)
                });
                let succ_case = (lam [m: nat_type] {
                    let nm = (call core.int_nonneg, (var m));
                    (lam [_ih: (id int_type, (call core.int_neg, (call core.int_neg, nm)), nm)]
                        (refl int_type, (call core.int_nonneg, (call core.nat_succ, (var m)))))
                });
                (apply nrec, nmotive, (refl int_type, (decl core.int_zero)), succ_case, (var k))
            });
            let negsucc = (lam [k: nat_type] (refl int_type, (call core.int_negsucc, (var k))));
            (lam [x: int_type] (apply irec, imotive, nonneg, negsucc, (var x)))
        }
    }?;

    // 15. int_add_neg_right : Π(x : Int). Id Int (int_add x (int_neg x)) int_zero
    let int_add_neg_right = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [x: int_type]
            (id int_type, (call core.int_add, (var x), (call core.int_neg, (var x))), (decl core.int_zero)))
        := {
            let hs = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_add, (var x), (call core.int_neg, (var x))), (decl core.int_zero)),
            ] {
                let sx = (call core.int_succ, (var x));
                let nsx = (call core.int_neg, sx);
                let nx = (call core.int_neg, (var x));
                let pnx = (call core.int_pred, nx);
                let sx_nx = (call core.int_add, sx, nx);
                let x_nx = (call core.int_add, (var x), nx);
                let s_x_nx = (call core.int_succ, x_nx);
                let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_succ, (var x)), (var _w))), nsx,
                    pnx, (call int_neg_succ, (var x)));
                (trans_chain int_type, (call core.int_add, sx, nsx), [(call core.int_add, sx, pnx), e1],
                    [(call core.int_pred, sx_nx), (call int_add_pred_right, sx, nx)],
                    [(call core.int_pred, s_x_nx), (cong int_type, int_type, (decl core.int_pred), sx_nx, s_x_nx, (call int_add_succ_left, (var x), nx))],
                    [x_nx, (call int_pred_succ, x_nx)], [(decl core.int_zero), (var ih)])
            });
            let hp = (lam [
                x: int_type,
                ih: (id int_type, (call core.int_add, (var x), (call core.int_neg, (var x))), (decl core.int_zero)),
            ] {
                let px = (call core.int_pred, (var x));
                let npx = (call core.int_neg, px);
                let nx = (call core.int_neg, (var x));
                let snx = (call core.int_succ, nx);
                let px_nx = (call core.int_add, px, nx);
                let x_nx = (call core.int_add, (var x), nx);
                let p_x_nx = (call core.int_pred, x_nx);
                let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_pred, (var x)), (var _w))), npx,
                    snx, (call int_neg_pred, (var x)));
                (trans_chain int_type, (call core.int_add, px, npx), [(call core.int_add, px, snx), e1],
                    [(call core.int_succ, px_nx), (call int_add_succ_right, px, nx)],
                    [(call core.int_succ, p_x_nx), (cong int_type, int_type, (decl core.int_succ), px_nx, p_x_nx, (call int_add_pred_left, (var x), nx))],
                    [x_nx, (call int_succ_pred, x_nx)], [(decl core.int_zero), (var ih)])
            });
            (call int_step_ind,
                (lam [x: int_type]
                    (id int_type, (call core.int_add, (var x), (call core.int_neg, (var x))), (decl core.int_zero))),
                (refl int_type, (decl core.int_zero)), hs, hp)
        }
    }?;

    // 16. int_add_neg_left : Π(x : Int). Id Int (int_add (int_neg x) x) int_zero
    let int_add_neg_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [x: int_type]
        => (id int_type, (call core.int_add, (call core.int_neg, (var x)), (var x)), (decl core.int_zero))
        := {
            let nx = (call core.int_neg, (var x));
            (trans int_type, (call core.int_add, nx, (var x)), (call core.int_add, (var x), nx), (decl core.int_zero),
                (call int_add_comm, nx, (var x)), (call int_add_neg_right, (var x)))
        }
    }?;

    // 17. int_neg_add : Π(a y : Int). Id Int (int_neg (int_add a y)) (int_add (int_neg a) (int_neg y))
    let int_neg_add = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let ind = (decl int_step_ind);
        [a: int_type]
        => (pi [y: int_type]
            (id int_type, (call core.int_neg, (call core.int_add, (var a), (var y))),
                (call core.int_add, (call core.int_neg, (var a)), (call core.int_neg, (var y)))))
        := {
            let motive = (lam [y: int_type]
                (id int_type, (call core.int_neg, (call core.int_add, (var a), (var y))),
                    (call core.int_add, (call core.int_neg, (var a)), (call core.int_neg, (var y)))));
            let hs = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_neg, (call core.int_add, (var a), (var x))),
                    (call core.int_add, (call core.int_neg, (var a)), (call core.int_neg, (var x))));
                (lam [ih: ih_ty] {
                    let sx = (call core.int_succ, (var x));
                    let asx = (call core.int_add, (var a), sx);
                    let ax = (call core.int_add, (var a), (var x));
                    let sax = (call core.int_succ, ax);
                    let nax = (call core.int_neg, ax);
                    let na = (call core.int_neg, (var a));
                    let nx = (call core.int_neg, (var x));
                    let nanx = (call core.int_add, na, nx);
                    let m3 = (call core.int_pred, nanx);
                    let pnx = (call core.int_pred, nx);
                    let integer_sum_4 = (call core.int_add, na, pnx);
                    let nsx = (call core.int_neg, sx);
                    let congruence_proof_5 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_neg, (var a)), (var _w))), pnx,
                        nsx, (sym int_type, nsx, pnx, (call int_neg_succ, (var x))));
                    (trans_chain int_type, (call core.int_neg, asx),
                        [(call core.int_neg, sax), (cong int_type, int_type, (decl core.int_neg), asx, sax, (call int_add_succ_right, (var a), (var x)))],
                        [(call core.int_pred, nax), (call int_neg_succ, ax)],
                        [m3, (cong int_type, int_type, (decl core.int_pred), nax, nanx, (var ih))],
                        [integer_sum_4, (sym int_type, integer_sum_4, m3, (call int_add_pred_right, na, nx))],
                        [(call core.int_add, na, nsx), congruence_proof_5])
                })
            });
            let hp = (lam [x: int_type] {
                let ih_ty = (id int_type, (call core.int_neg, (call core.int_add, (var a), (var x))),
                    (call core.int_add, (call core.int_neg, (var a)), (call core.int_neg, (var x))));
                (lam [ih: ih_ty] {
                    let px = (call core.int_pred, (var x));
                    let apx = (call core.int_add, (var a), px);
                    let ax = (call core.int_add, (var a), (var x));
                    let pax = (call core.int_pred, ax);
                    let nax = (call core.int_neg, ax);
                    let na = (call core.int_neg, (var a));
                    let nx = (call core.int_neg, (var x));
                    let nanx = (call core.int_add, na, nx);
                    let m3 = (call core.int_succ, nanx);
                    let snx = (call core.int_succ, nx);
                    let integer_sum_4 = (call core.int_add, na, snx);
                    let npx = (call core.int_neg, px);
                    let congruence_proof_5 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_neg, (var a)), (var _w))), snx,
                        npx, (sym int_type, npx, snx, (call int_neg_pred, (var x))));
                    (trans_chain int_type, (call core.int_neg, apx),
                        [(call core.int_neg, pax), (cong int_type, int_type, (decl core.int_neg), apx, pax, (call int_add_pred_right, (var a), (var x)))],
                        [(call core.int_succ, nax), (call int_neg_pred, ax)],
                        [m3, (cong int_type, int_type, (decl core.int_succ), nax, nanx, (var ih))],
                        [integer_sum_4, (sym int_type, integer_sum_4, m3, (call int_add_succ_right, na, nx))],
                        [(call core.int_add, na, npx), congruence_proof_5])
                })
            });
            (apply ind, motive, (refl int_type, (call core.int_neg, (var a))), hs, hp)
        }
    }?;

    // 18. int_sub_zero : Π(a : Int). Id Int (int_sub a int_zero) a
    let int_sub_zero = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type]
        => (id int_type, (call core.int_sub, (var a), (decl core.int_zero)), (var a))
        := (refl int_type, (var a))
    }?;

    // 19. int_sub_self_zero : Π(a : Int). Id Int (int_sub a a) int_zero
    let int_sub_self_zero = define_term! { arena, declarations,
        let int_type = (decl core.int);
        (pi [a: int_type] (id int_type, (call core.int_sub, (var a), (var a)), (decl core.int_zero)))
        := (lam [a: (decl core.int)] (call int_add_neg_right, (var a)))
    }?;

    // 20. int_add_cancel_sub : Π(a y : Int). Id Int (int_add (int_sub a y) y) a
    let int_add_cancel_sub = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [a: int_type, y: int_type]
        => (id int_type, (call core.int_add, (call core.int_sub, (var a), (var y)), (var y)), (var a))
        := {
            let ny = (call core.int_neg, (var y));
            let nyy = (call core.int_add, ny, (var y));
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), nyy, (decl core.int_zero),
                (call int_add_neg_left, (var y)));
            (trans_chain int_type, (call core.int_add, (call core.int_add, (var a), ny), (var y)),
                [(call core.int_add, (var a), nyy), (call int_add_assoc, (var a), ny, (var y))],
                [(call core.int_add, (var a), (decl core.int_zero)), e2],
                [(var a), (call int_add_zero_right, (var a))])
        }
    }?;

    // 21. int_add_right_inv : Π(a y z : Int). Id Int (int_add a y) z -> Id Int a (int_sub z y)
    let int_add_right_inv = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h: (id int_type, (call core.int_add, (var a), (var y)), (var z)),
        ]
        => (id int_type, (var a), (call core.int_sub, (var z), (var y)))
        := {
            let ay = (call core.int_add, (var a), (var y));
            let ny = (call core.int_neg, (var y));
            let yny = (call core.int_add, (var y), ny);
            let zero = (decl core.int_zero);
            let integer_sum_0 = (call core.int_add, (var a), zero);
            let a_yny = (call core.int_add, (var a), yny);
            let ay_ny = (call core.int_add, ay, ny);
            let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var a), (var _w))), zero, yny,
                (sym int_type, yny, zero, (call int_add_neg_right, (var y))));
            let e4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (call core.int_neg, (var y)))), ay,
                (var z), (var h));
            (trans_chain int_type, (var a), [integer_sum_0, (sym int_type, integer_sum_0, (var a), (call int_add_zero_right, (var a)))],
                [a_yny, e2], [ay_ny, (sym int_type, ay_ny, a_yny, (call int_add_assoc, (var a), (var y), ny))],
                [(call core.int_add, (var z), ny), e4])
        }
    }?;

    // 22. int_sub_right_inv : Π(a y z : Int). Id Int (int_sub a y) z -> Id Int a (int_add z y)
    let int_sub_right_inv = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            a: int_type,
            y: int_type,
            z: int_type,
            h: (id int_type, (call core.int_sub, (var a), (var y)), (var z)),
        ]
        => (id int_type, (var a), (call core.int_add, (var z), (var y)))
        := {
            let sub = (call core.int_sub, (var a), (var y));
            let sub_y = (call core.int_add, sub, (var y));
            (trans int_type, (var a), sub_y, (call core.int_add, (var z), (var y)),
                (sym int_type, sub_y, (var a), (call int_add_cancel_sub, (var a), (var y))),
                (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (var y))), sub, (var z), (var h)))
        }
    }?;

    // 23. int_add_nonneg_add : Π(m k : Nat). Id Int (int_add (NonNeg m) (NonNeg k)) (NonNeg (nat_add m k))
    let int_add_nonneg_add = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        [m: nat_type]
        => (pi [k: nat_type]
            (id int_type, (call core.int_add, (call core.int_nonneg, (var m)), (call core.int_nonneg, (var k))),
                (call core.int_nonneg, (call core.nat_add, (var m), (var k)))))
        := {
            let motive = (lam [j: nat_type]
                (pi [k: nat_type]
                    (id int_type, (call core.int_add, (call core.int_nonneg, (var j)), (call core.int_nonneg, (var k))),
                        (call core.int_nonneg, (call core.nat_add, (var j), (var k))))));
            let succ_case = (lam [j: nat_type] {
                let ih_ty = (pi [k: nat_type]
                    (id int_type, (call core.int_add, (call core.int_nonneg, (var j)), (call core.int_nonneg, (var k))),
                        (call core.int_nonneg, (call core.nat_add, (var j), (var k)))));
                (lam [ih: ih_ty, k: nat_type] {
                    let nj = (call core.int_nonneg, (var j));
                    let nk = (call core.int_nonneg, (var k));
                    let nj_nk = (call core.int_add, nj, nk);
                    let njk = (call core.int_nonneg, (call core.nat_add, (var j), (var k)));
                    (trans int_type, (call core.int_add, (call core.int_nonneg, (call core.nat_succ, (var j))), nk),
                        (call core.int_succ, nj_nk), (call core.int_succ, njk), (call int_add_succ_left, nj, nk),
                        (cong int_type, int_type, (decl core.int_succ), nj_nk, njk, (apply (var ih), (var k))))
                })
            });
            (apply nrec, motive, (lam [k: nat_type] (call int_add_zero_left, (call core.int_nonneg, (var k)))), succ_case,
                (var m))
        }
    }?;

    // 24. int_nonneg_succ_ne_zero : Π(k : Nat). Id Int (NonNeg (Succ k)) int_zero -> Empty
    let int_nonneg_succ_ne_zero = define_term! { arena, declarations,
        let int_type = (decl core.int);
        let empty = (empty);
        let nat_type = (decl core.nat);
        (pi [k: (decl core.nat)]
            (arrow (id int_type, (call core.int_nonneg, (call core.nat_succ, (var k))), (decl core.int_zero)), empty))
        := {
            let box_empty = (boxed empty);
            let two = (two);
            let t0 = (type_sort 0);
            let irec1 = (decl_level core.int_rec, 1);
            let nrec1 = (decl_level core.nat_rec, 1);
            let disc = (lam [x: int_type] {
                let nonneg = (lam [j: nat_type] {
                    let ns = (lam [_m: nat_type, _ih: t0] box_empty);
                    (apply nrec1, (lam [_: nat_type] t0), two, ns, (var j))
                });
                (apply irec1, (lam [_: int_type] t0), nonneg, (lam [_j: nat_type] box_empty), (var x))
            });
            (lam [
                k: nat_type,
                h: (id int_type, (call core.int_nonneg, (call core.nat_succ, (var k))), (decl core.int_zero)),
            ] {
                let nsk = (call core.int_nonneg, (call core.nat_succ, (var k)));
                (box_eliminate (lam [_b: box_empty] empty), (lam [e: empty] (var e)),
                    (transport int_type, disc, (decl core.int_zero), nsk, (sym int_type, nsk, (decl core.int_zero), (var h)),
                        (two_zero)))
            })
        }
    }?;

    // 25. int_add_nonneg_succ_ne_self : Π(a : Int) (k : Nat). Id Int (int_add a (NonNeg (Succ k))) a -> Empty
    let int_add_nonneg_succ_ne_self = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let empty = (empty);
        [
            a: int_type,
            k: nat_type,
            h: (id int_type, (call core.int_add, (var a), (call core.int_nonneg, (call core.nat_succ, (var k)))), (var a)),
        ]
        => empty
        := {
            let nsk = (call core.int_nonneg, (call core.nat_succ, (var k)));
            let nsk_eq_sub = (call int_add_right_inv, nsk, (var a), (var a),
                (trans int_type, (call core.int_add, nsk, (var a)), (call core.int_add, (var a), nsk), (var a),
                    (call int_add_comm, nsk, (var a)), (var h)));
            (call int_nonneg_succ_ne_zero, (var k),
                (trans int_type, nsk, (call core.int_sub, (var a), (var a)), (decl core.int_zero), nsk_eq_sub,
                    (call int_sub_self_zero, (var a))))
        }
    }?;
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

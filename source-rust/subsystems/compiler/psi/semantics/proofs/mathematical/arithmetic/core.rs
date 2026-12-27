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
    let nat_add = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let rec = (decl_level nat_rec, 0);
        (arrow nat_type, nat_type, nat_type)
        := {
            let motive = (lam [_: nat_type] (arrow nat_type, nat_type));
            let z_case = (lam [y: nat_type] (var y));
            let s_case = (lam [_a: nat_type, ih: (arrow nat_type, nat_type), y: nat_type]
                (call nat_succ, (apply (var ih), (var y))));
            (lam [x: nat_type] (apply rec, motive, z_case, s_case, (var x)))
        }
    }?;

    // 3b. nat_double : Nat -> Nat
    //     nat_double 0 = 0
    //     nat_double (S n) = S (S (nat_double n))
    let nat_double = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let rec = (decl_level nat_rec, 0);
        (arrow (decl nat), (decl nat))
        := {
            let motive = (lam [_: nat_type] nat_type);
            let z_case = (decl nat_zero);
            let s_case = (lam [_a: nat_type, ih: nat_type] (call nat_succ, (call nat_succ, (var ih))));
            (lam [x: nat_type] (apply rec, motive, z_case, s_case, (var x)))
        }
    }?;

    // 4. nat_mul : Nat -> Nat -> Nat
    //    nat_mul 0 b = 0
    //    nat_mul (S a) b = nat_add b (nat_mul a b)
    let nat_mul = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let rec = (decl_level nat_rec, 0);
        (arrow nat_type, nat_type, nat_type)
        := {
            let motive = (lam [_: nat_type] (arrow nat_type, nat_type));
            let z_case = (lam [_y: nat_type] (decl nat_zero));
            let s_case = (lam [_a: nat_type, ih: (arrow nat_type, nat_type), y: nat_type]
                (call nat_add, (var y), (apply (var ih), (var y))));
            (lam [x: nat_type] (apply rec, motive, z_case, s_case, (var x)))
        }
    }?;

    // 5. int_zero = NonNeg 0, int_one = NonNeg 1, int_neg_one = NegSucc 0, int_neg_two = NegSucc 1
    let int_zero =
        define_term! { arena, declarations, (decl int) := (call int_nonneg, (decl nat_zero)) }?;
    let int_one = define_term! { arena, declarations, (decl int) := (call int_nonneg, (call nat_succ, (decl nat_zero))) }?;
    let int_neg_one =
        define_term! { arena, declarations, (decl int) := (call int_negsucc, (decl nat_zero)) }?;
    let int_neg_two = define_term! { arena, declarations, (decl int) := (call int_negsucc, (call nat_succ, (decl nat_zero))) }?;

    // 6. int_succ : Int -> Int
    //    NonNeg n => NonNeg (Succ n)
    //    NegSucc Zero => NonNeg Zero
    //    NegSucc (Succ n) => NegSucc n
    let int_succ = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let int_type = (decl int);
        let irec = (decl_level int_rec, 0);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl int))
        := {
            let imotive = (lam [_: int_type] int_type);
            let nonneg_case = (lam [k: nat_type] (call int_nonneg, (call nat_succ, (var k))));
            let negsucc_case = (lam [k: nat_type] {
                let succ_case = (lam [m: nat_type, _ih: int_type] (call int_negsucc, (var m)));
                (apply nrec, (lam [_: nat_type] int_type), (decl int_zero), succ_case, (var k))
            });
            (lam [x: int_type] (apply irec, imotive, nonneg_case, negsucc_case, (var x)))
        }
    }?;

    // 7. int_pred : Int -> Int
    //    NonNeg Zero => NegSucc Zero
    //    NonNeg (Succ n) => NonNeg n
    //    NegSucc n => NegSucc (Succ n)
    let int_pred = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let int_type = (decl int);
        let irec = (decl_level int_rec, 0);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl int))
        := {
            let imotive = (lam [_: int_type] int_type);
            let nonneg_case = (lam [k: nat_type] {
                let succ_case = (lam [m: nat_type, _ih: int_type] (call int_nonneg, (var m)));
                (apply nrec, (lam [_: nat_type] int_type), (decl int_neg_one), succ_case, (var k))
            });
            let negsucc_case = (lam [k: nat_type] (call int_negsucc, (call nat_succ, (var k))));
            (lam [x: int_type] (apply irec, imotive, nonneg_case, negsucc_case, (var x)))
        }
    }?;

    // 8. int_neg : Int -> Int
    //    NonNeg Zero => NonNeg Zero
    //    NonNeg (Succ n) => NegSucc n
    //    NegSucc n => NonNeg (Succ n)
    let int_neg = define_term! { arena, declarations,
        let nat_type = (decl nat);
        let int_type = (decl int);
        let irec = (decl_level int_rec, 0);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl int))
        := {
            let imotive = (lam [_: int_type] int_type);
            let nonneg_case = (lam [k: nat_type] {
                let succ_case = (lam [m: nat_type, _ih: int_type] (call int_negsucc, (var m)));
                (apply nrec, (lam [_: nat_type] int_type), (decl int_zero), succ_case, (var k))
            });
            let negsucc_case = (lam [k: nat_type] (call int_nonneg, (call nat_succ, (var k))));
            (lam [x: int_type] (apply irec, imotive, nonneg_case, negsucc_case, (var x)))
        }
    }?;

    // 9. int_add_nat : Int -> Nat -> Int
    //    int_add_nat a 0 = a
    //    int_add_nat a (S n) = int_succ (int_add_nat a n)
    let int_add_nat = define_term! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl nat), (decl int))
        := (lam [a: int_type, k: nat_type] {
            let succ_case = (lam [_m: nat_type, ih: int_type] (call int_succ, (var ih)));
            (apply nrec, (lam [_: nat_type] int_type), (var a), succ_case, (var k))
        })
    }?;

    // 10. int_sub_nat : Int -> Nat -> Int
    //     int_sub_nat a 0 = a
    //     int_sub_nat a (S n) = int_pred (int_sub_nat a n)
    let int_sub_nat = define_term! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl nat), (decl int))
        := (lam [a: int_type, k: nat_type] {
            let succ_case = (lam [_m: nat_type, ih: int_type] (call int_pred, (var ih)));
            (apply nrec, (lam [_: nat_type] int_type), (var a), succ_case, (var k))
        })
    }?;

    // 11. int_add : Int -> Int -> Int
    //     int_add a (NonNeg n) = int_add_nat a n
    //     int_add a (NegSucc n) = int_pred (int_sub_nat a n)
    let int_add = define_theorem! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        let irec = (decl_level int_rec, 0);
        [a: int_type, y: int_type]
        => int_type
        := (apply irec, (lam [_: int_type] int_type), (lam [k: nat_type] (call int_add_nat, (var a), (var k))),
            (lam [k: nat_type] (call int_pred, (call int_sub_nat, (var a), (var k)))), (var y))
    }?;

    // 12. int_sub : Int -> Int -> Int := λ a y. int_add a (int_neg y)
    let int_sub = define_theorem! { arena, declarations,
        let int_type = (decl int);
        [a: int_type, y: int_type]
        => int_type
        := (call int_add, (var a), (call int_neg, (var y)))
    }?;

    // 13. int_mul_nat : Int -> Nat -> Int
    //     int_mul_nat a 0 = 0
    //     int_mul_nat a (S n) = int_add (int_mul_nat a n) a
    let int_mul_nat = define_term! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        let nrec = (decl_level nat_rec, 0);
        (arrow (decl int), (decl nat), (decl int))
        := (lam [a: int_type, k: nat_type] {
            let succ_case = (lam [_m: nat_type, ih: int_type] (call int_add, (var ih), (var a)));
            (apply nrec, (lam [_: nat_type] int_type), (decl int_zero), succ_case, (var k))
        })
    }?;

    // 14. int_mul : Int -> Int -> Int
    //     int_mul a (NonNeg n) = int_mul_nat a n
    //     int_mul a (NegSucc n) = int_neg (int_add (int_mul_nat a n) a)
    let int_mul = define_theorem! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        let irec = (decl_level int_rec, 0);
        [a: int_type, y: int_type]
        => int_type
        := (apply irec, (lam [_: int_type] int_type), (lam [k: nat_type] (call int_mul_nat, (var a), (var k))),
            (lam [k: nat_type] (call int_neg, (call int_add, (call int_mul_nat, (var a), (var k)), (var a)))),
            (var y))
    }?;

    // 15. int_double : Int -> Int
    //     int_double (NonNeg k) = NonNeg (nat_double k)
    //     int_double (NegSucc k) = NegSucc (Succ (nat_double k))
    //     Weak-head normalizing a k-bit numeral only steps through its outer
    //     Int constructors (O(k) steps) without forcing nat_double to unary.
    let int_double = define_term! { arena, declarations,
        let int_type = (decl int);
        let irec = (decl_level int_rec, 0);
        (arrow (decl int), (decl int))
        := {
            let motive = (lam [_: int_type] int_type);
            let nonneg = (lam [k: (decl nat)] (call int_nonneg, (call nat_double, (var k))));
            let negsucc = (lam [k: (decl nat)] (call int_negsucc, (call nat_succ, (call nat_double, (var k)))));
            (lam [x: int_type] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 16. int_odd : Int -> Int
    //     int_odd (NonNeg k) = NonNeg (Succ (nat_double k))
    //     int_odd (NegSucc k) = NegSucc (nat_double k)
    let int_odd = define_term! { arena, declarations,
        let int_type = (decl int);
        let irec = (decl_level int_rec, 0);
        (arrow (decl int), (decl int))
        := {
            let motive = (lam [_: int_type] int_type);
            let nonneg = (lam [k: (decl nat)] (call int_nonneg, (call nat_succ, (call nat_double, (var k)))));
            let negsucc = (lam [k: (decl nat)] (call int_negsucc, (call nat_double, (var k))));
            (lam [x: int_type] (apply irec, motive, nonneg, negsucc, (var x)))
        }
    }?;

    // 17. int_le : Int -> Int -> Type 0
    //     int_le a b := Σ(k : Nat). Id Int (int_add a (NonNeg k)) b
    let int_le = define_term! { arena, declarations,
        let int_type = (decl int);
        let nat_type = (decl nat);
        (arrow (decl int), (decl int), (type_sort 0))
        := (lam [a: int_type, y: int_type]
            (sigma [k: nat_type] (id int_type, (call int_add, (var a), (call int_nonneg, (var k))), (var y))))
    }?;

    // 18. int_lt : Int -> Int -> Type 0
    //     int_lt a b := int_le (int_add a int_one) b
    let int_lt = define_term! { arena, declarations,
        let int_type = (decl int);
        (arrow (decl int), (decl int), (type_sort 0))
        := (lam [a: int_type, y: int_type] (call int_le, (call int_add, (var a), (decl int_one)), (var y)))
    }?;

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

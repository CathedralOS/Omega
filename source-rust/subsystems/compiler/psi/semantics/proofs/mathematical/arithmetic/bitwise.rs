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
    let nat_lsb = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.nat), (two))
        := {
            let motive = (lam [_: nat_type] two);
            let zero_bit = (two_zero);
            let succ_case = (lam [_k: nat_type, ih: two] (case_two (lam [_: two] two), (two_one), (two_zero), (var ih)));
            (lam [x: nat_type] (apply nrec, motive, zero_bit, succ_case, (var x)))
        }
    }?;

    // 2. nat_half : Nat -> Nat
    //    nat_half 0 = 0
    //    nat_half (S n) = CaseTwo (nat_lsb n) [0 => nat_half n, 1 => S (nat_half n)]
    let nat_half = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (decl core.nat), (decl core.nat))
        := {
            let motive = (lam [_: nat_type] nat_type);
            let zero_nat = (decl core.nat_zero);
            let succ_case = (lam [k: nat_type, ih: nat_type]
                (case_two (lam [_: two] nat_type), (var ih), (call core.nat_succ, (var ih)), (call nat_lsb, (var k))));
            (lam [x: nat_type] (apply nrec, motive, zero_nat, succ_case, (var x)))
        }
    }?;

    // 3. nat_bit_cons : Two -> Nat -> Nat
    //    nat_bit_cons 0 q = nat_double q
    //    nat_bit_cons 1 q = S (nat_double q)
    let nat_bit_cons = define_term! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        (arrow (two), (decl core.nat), (decl core.nat))
        := (lam [bit: two, q: nat_type] {
            let dq = (call core.nat_double, (var q));
            (case_two (lam [_: two] nat_type), dq, (call core.nat_succ, dq), (var bit))
        })
    }?;

    // 4. nat_bit_op : (Two -> Two -> Two) -> Nat -> Nat -> Nat -> Nat
    //    nat_bit_op op 0 a y = 0
    //    nat_bit_op op (S f) a y =
    //      nat_bit_cons (op (nat_lsb a) (nat_lsb y)) (nat_bit_op op f (nat_half a) (nat_half y))
    let nat_bit_op = define_term! { arena, declarations,
        let two = (two);
        let nat_type = (decl core.nat);
        let nrec = (decl_level core.nat_rec, 0);
        (arrow (arrow two, two, two), nat_type, nat_type, nat_type, nat_type)
        := {
            let induction_hypothesis_type = (arrow nat_type, nat_type, nat_type);
            (lam [op: (arrow two, two, two), fuel: nat_type] {
                let zero_case = (lam [_a: nat_type, _y: nat_type] (decl core.nat_zero));
                let succ_case = (lam [_f: nat_type, ih: induction_hypothesis_type, a: nat_type, y: nat_type]
                    (call nat_bit_cons, (apply (var op), (call nat_lsb, (var a)), (call nat_lsb, (var y))),
                        (apply (var ih), (call nat_half, (var a)), (call nat_half, (var y)))));
                (apply nrec, (lam [_: nat_type] induction_hypothesis_type), zero_case, succ_case, (var fuel))
            })
        }
    }?;

    // 5. bool_and, bool_or, bool_and_not : Two -> Two -> Two
    let bool_and = define_theorem! { arena, declarations,
        let two = (two);
        [x: two, y: two]
        => two
        := (case_two (lam [_: two] two), (two_zero), (var y), (var x))
    }?;

    let bool_or = define_theorem! { arena, declarations,
        let two = (two);
        [x: two, y: two]
        => two
        := (case_two (lam [_: two] two), (var y), (two_one), (var x))
    }?;

    let bool_and_not = define_theorem! { arena, declarations,
        let two = (two);
        [x: two, y: two]
        => two
        := (case_two (lam [_: two] two), (var x), (two_zero), (var y))
    }?;

    // 6. nat_and, nat_or, nat_and_not : Nat -> Nat -> Nat
    let nat_and = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        [a: nat_type, y: nat_type]
        => nat_type
        := (call nat_bit_op, (decl bool_and), (call core.nat_add, (var a), (var y)), (var a), (var y))
    }?;

    let nat_or = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        [a: nat_type, y: nat_type]
        => nat_type
        := (call nat_bit_op, (decl bool_or), (call core.nat_add, (var a), (var y)), (var a), (var y))
    }?;

    let nat_and_not = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        [a: nat_type, y: nat_type]
        => nat_type
        := (call nat_bit_op, (decl bool_and_not), (call core.nat_add, (var a), (var y)), (var a), (var y))
    }?;

    // 7. int_and : Int -> Int -> Int (two's-complement bitwise AND, agreeing with all fixed widths)
    //    int_and (NonNeg a)  (NonNeg y)  = NonNeg  (nat_and a y)
    //    int_and (NonNeg a)  (NegSucc y) = NonNeg  (nat_and_not a y)
    //    int_and (NegSucc a) (NonNeg y)  = NonNeg  (nat_and_not y a)
    //    int_and (NegSucc a) (NegSucc y) = NegSucc (nat_or a y)
    let int_and = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [x: int_type, y: int_type]
        => int_type
        := {
            let right_term = (var y);
            let a_nn = (lam [na: nat_type] {
                let na = (var na);
                (apply irec, (lam [_: int_type] int_type),
                    (lam [nb: nat_type] (call core.int_nonneg, (call nat_and, (shift na, 0, 1), (var nb)))),
                    (lam [nb: nat_type] (call core.int_nonneg, (call nat_and_not, (shift na, 0, 1), (var nb)))),
                    (shift right_term, 0, 1))
            });
            let a_ns = (lam [na: nat_type] {
                let na = (var na);
                (apply irec, (lam [_: int_type] int_type),
                    (lam [nb: nat_type] (call core.int_nonneg, (call nat_and_not, (var nb), (shift na, 0, 1)))),
                    (lam [nb: nat_type] (call core.int_negsucc, (call nat_or, (shift na, 0, 1), (var nb)))),
                    (shift right_term, 0, 1))
            });
            (apply irec, (lam [_: int_type] int_type), a_nn, a_ns, (var x))
        }
    }?;

    // 8. int_or : Int -> Int -> Int (two's-complement bitwise OR, agreeing with all fixed widths)
    //    int_or (NonNeg a)  (NonNeg y)  = NonNeg  (nat_or a y)
    //    int_or (NonNeg a)  (NegSucc y) = NegSucc (nat_and_not y a)
    //    int_or (NegSucc a) (NonNeg y)  = NegSucc (nat_and_not a y)
    //    int_or (NegSucc a) (NegSucc y) = NegSucc (nat_and a y)
    let int_or = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        let nat_type = (decl core.nat);
        let irec = (decl_level core.int_rec, 0);
        [x: int_type, y: int_type]
        => int_type
        := {
            let right_term = (var y);
            let a_nn = (lam [na: nat_type] {
                let na = (var na);
                (apply irec, (lam [_: int_type] int_type),
                    (lam [nb: nat_type] (call core.int_nonneg, (call nat_or, (shift na, 0, 1), (var nb)))),
                    (lam [nb: nat_type] (call core.int_negsucc, (call nat_and_not, (var nb), (shift na, 0, 1)))),
                    (shift right_term, 0, 1))
            });
            let a_ns = (lam [na: nat_type] {
                let na = (var na);
                (apply irec, (lam [_: int_type] int_type),
                    (lam [nb: nat_type] (call core.int_negsucc, (call nat_and_not, (shift na, 0, 1), (var nb)))),
                    (lam [nb: nat_type] (call core.int_negsucc, (call nat_and, (shift na, 0, 1), (var nb)))),
                    (shift right_term, 0, 1))
            });
            (apply irec, (lam [_: int_type] int_type), a_nn, a_ns, (var x))
        }
    }?;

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

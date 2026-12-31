// Emits unary `Nat` Euclidean division (`nat_div_rem`), its specification and uniqueness
// theorems, and shared `NatPair`/`BinDivRem` inductives for `binary/div_sqrt`.

use super::*;

pub(super) struct NatDivOps {
    pub(super) nat_pair_ty: u32, // `NatPair := MkNP Nat Nat` carrying `(q, r)` or `(s, r)`.
    pub(super) np_mk: u32,
    pub(super) np_rec: u32,
    pub(super) bin_div_rem_ty: u32, // `BinDivRem := MkBDR BinInt BinInt` for lifted binary outputs.
    pub(super) bin_div_rem_mk: u32,
    pub(super) bin_div_rem_rec: u32,
    pub(super) int_nonneg_inj: u32,
    pub(super) int_add_cancel_left: u32,
    pub(super) nat_nonneg: u32,
    pub(super) nat_le_neq_to_lt: u32,
    pub(super) nat_eq_from_not_lt: u32,
    pub(super) nat_div_rem: u32, // Rollover counter on `a`: increments `r`, resets to 0 when `S r == d`.
    pub(super) nat_div_rem_unique: u32,
}

pub(super) fn emit_nat_div_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    cmp: IntegerCompareOps,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
) -> Option<NatDivOps> {
    let nat_t = arena.insert(Term::Constant {
        declaration: core.nat,
        levels: Vec::new(),
    });
    let bi_t = arena.insert(Term::Constant {
        declaration: ops.bin_int,
        levels: Vec::new(),
    });

    // 1. Inductive NatPair := MkNP Nat Nat
    let nat_pair_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(nat_t),
            PlainField::Payload(nat_t),
        ]])?,
    )?;
    let (np_mk, np_rec) = (nat_pair_ty + 1, nat_pair_ty + 2);

    // 2. Inductive BinDivRem := MkBDR BinInt BinInt
    let bin_div_rem_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bi_t),
            PlainField::Payload(bi_t),
        ]])?,
    )?;
    let (bin_div_rem_mk, bin_div_rem_rec) = (bin_div_rem_ty + 1, bin_div_rem_ty + 2);

    // 3. Helper: int_nonneg_inj : Π(a b : Nat). Id Int (NonNeg a) (NonNeg b) -> Id Nat a b
    let int_nonneg_inj = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let irec = (decl_level core.int_rec, 0);
        (pi [a: nat_type, b_: nat_type]
            (arrow (id int_type, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_))),
                (id nat_type, (var a), (var b_))))
        := {
            let proj = (lam [z: int_type]
                (apply irec, (lam [_: int_type] nat_type), (lam [k: nat_type] (var k)), (lam [_: nat_type] (decl core.nat_zero)),
                    (var z)));
            (lam [
                a: nat_type,
                b_: nat_type,
                h: (id int_type, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_))),
            ]
                (cong int_type, nat_type, proj, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_)), (var h)))
        }
    }?;

    // 4. Helper: int_add_cancel_left : Π(k a b : Int). Id Int (k + a) (k + b) -> Id Int a b
    let int_add_cancel_left = define_theorem! { arena, declarations,
        let int_type = (decl core.int);
        [
            k: int_type,
            a: int_type,
            b_: int_type,
            h: (id int_type, (call core.int_add, (var k), (var a)), (call core.int_add, (var k), (var b_))),
        ]
        => (id int_type, (var a), (var b_))
        := {
            let ka = (call core.int_add, (var k), (var a));
            let kb = (call core.int_add, (var k), (var b_));
            let ak = (call core.int_add, (var a), (var k));
            let bk = (call core.int_add, (var b_), (var k));
            let sub_k = (lam [_w: int_type] (call core.int_sub, (var _w), (var k)));
            let e1 = (sym int_type, (call core.int_sub, ka, (var k)), (var a),
                (trans int_type, (call core.int_sub, ka, (var k)), (call core.int_sub, ak, (var k)), (var a),
                    (cong int_type, int_type, sub_k, ka, ak, (call order_laws.int_add_comm, (var k), (var a))),
                    (call binary_add_laws.int_sub_add_cancel_right, (var a), (var k))));
            (trans_chain int_type, (var a), [(call core.int_sub, ka, (var k)), e1],
                [(call core.int_sub, kb, (var k)), (cong int_type, int_type, sub_k, ka, kb, (var h))],
                [(var b_), (trans int_type, (call core.int_sub, kb, (var k)), (call core.int_sub, bk, (var k)), (var b_),
                        (cong int_type, int_type, sub_k, kb, bk, (call order_laws.int_add_comm, (var k), (var b_))),
                        (call binary_add_laws.int_sub_add_cancel_right, (var b_), (var k)))])
        }
    }?;

    // 5. Helper: nat_le_zero : Π(k : Nat). int_le int_zero (NonNeg k)
    let nat_nonneg = define_theorem! { arena, declarations,
        [k: (decl core.nat)]
        => (call core.int_le, (decl core.int_zero), (call core.int_nonneg, (var k)))
        := (pair (var k), (call order_laws.int_add_zero_left, (call core.int_nonneg, (var k))))
    }?;

    // 6. Helper: nat_le_neq_to_lt :
    //    Π(a b : Nat). int_le (NonNeg a) (NonNeg b) -> Id Two (nat_eq_bool a b) Zero -> int_lt (NonNeg a) (NonNeg b)
    let nat_le_neq_to_lt = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let two = (two);
        let int_type = (decl core.int);
        let nrec = (decl_level core.nat_rec, 0);
        [
            a: nat_type,
            b_: nat_type,
            hle: (call core.int_le, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_))),
            hne: (id two, (call cmp.nat_eq_bool, (var a), (var b_)), (two_zero)),
        ]
        => (call core.int_lt, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_)))
        := {
            let mk = (lam [k_: nat_type] {
                let na = (call core.int_nonneg, (var a));
                let nb = (call core.int_nonneg, (var b_));
                (arrow (id int_type, (call core.int_add, na, (call core.int_nonneg, (var k_))), nb), (call core.int_lt, na, nb))
            });
            let cz = (lam [
                eq0: (id int_type, (call core.int_add, (call core.int_nonneg, (var a)), (decl core.int_zero)),
                    (call core.int_nonneg, (var b_))),
            ] {
                let na = (call core.int_nonneg, (var a));
                let nb = (call core.int_nonneg, (var b_));
                let eq_ab = (call int_nonneg_inj, (var a), (var b_),
                    (trans int_type, na, (call core.int_add, na, (decl core.int_zero)), nb,
                        (sym int_type, (call core.int_add, na, (decl core.int_zero)), na, (call order_laws.int_add_zero_right, na)),
                        (var eq0)));
                let goal = (call core.int_lt, na, nb);
                let mot = (lam [_tw: two, _tp: (id two, (two_one), (var _tw))]
                    (case_two (lam [_b: two] (type_sort 0)), (shift goal, 0, 2), (id two, (two_one), (two_one)), (var _tw)));
                (id_eliminate mot, (refl two, (two_one)), (two_zero),
                    (trans two, (two_one), (call cmp.nat_eq_bool, (var a), (var a)), (two_zero),
                        (sym two, (call cmp.nat_eq_bool, (var a), (var a)), (two_one), (call cmp.nat_eq_bool_refl, (var a))),
                        (trans two, (call cmp.nat_eq_bool, (var a), (var a)), (call cmp.nat_eq_bool, (var a), (var b_)), (two_zero),
                            (cong nat_type, two, (lam [_w: nat_type] (call cmp.nat_eq_bool, (var a), (var _w))), (var a), (var b_), eq_ab),
                            (var hne))))
            });
            let cs = (lam ["k'": nat_type] {
                let ih_ty = (arrow
                    (id int_type, (call core.int_add, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var "k'"))),
                        (call core.int_nonneg, (var b_))),
                    (call core.int_lt, (call core.int_nonneg, (var a)), (call core.int_nonneg, (var b_))));
                (lam [
                    _ih: ih_ty,
                    eqs: (id int_type,
                        (call core.int_add, (call core.int_nonneg, (var a)), (call core.int_nonneg, (call core.nat_succ, (var "k'")))),
                        (call core.int_nonneg, (var b_))),
                ] {
                    let na = (call core.int_nonneg, (var a));
                    let nb = (call core.int_nonneg, (var b_));
                    let nkp = (call core.int_nonneg, (var "k'"));
                    let one = (decl core.int_one);
                    let nsk = (call core.int_nonneg, (call core.nat_succ, (var "k'")));
                    let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call core.int_nonneg, (var a)), (var _w))),
                        (call core.int_add, one, nkp), nsk,
                        (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), (var "k'")));
                    (ascribe (call core.int_lt, na, nb),
                        (pair (var "k'"),
                            (trans_chain int_type, (call core.int_add, (call core.int_add, na, one), nkp),
                                [(call core.int_add, na, (call core.int_add, one, nkp)), (call order_laws.int_add_assoc, na, one, nkp)],
                                [(call core.int_add, na, nsk), e2], [nb, (var eqs)])))
                })
            });
            (apply nrec, mk, cz, cs, (fst (var hle)), (snd (var hle)))
        }
    }?;

    // 7. Helper: nat_eq_from_not_lt :
    //    Π(x y : Nat). (int_lt (NonNeg x) (NonNeg y) -> Empty)
    //               -> (int_lt (NonNeg y) (NonNeg x) -> Empty) -> Id Nat x y
    let nat_eq_from_not_lt = define_term! { arena, declarations, |builder|
            let nat_type = (decl core.nat);
            let empty = (empty);
            let int_type = (decl core.int);
            let nrec = (decl_level core.nat_rec, 0);
            (pi [x: nat_type, y: nat_type] {
                let nx = (call core.int_nonneg, (var x));
                let ny = (call core.int_nonneg, (var y));
                (arrow (arrow (call core.int_lt, nx, ny), empty), (arrow (call core.int_lt, ny, nx), empty),
                    (id nat_type, (var x), (var y)))
            })
            := {
                let zero_lt_succ = (expr |builder: &Builder<'_>, index_term: TermHandle| kernel_term!(builder, {
        let one = (decl core.int_one);
        let nk = (call core.int_nonneg, index_term);
        let nsk = (call core.int_nonneg, (call core.nat_succ, index_term));
        let z1 = (call core.int_add, (decl core.int_zero), one);
        let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift nk, 0, 1))), z1, one,
            (call order_laws.int_add_zero_left, one));
        (ascribe (call core.int_lt, (decl core.int_zero), nsk),
            (pair index_term,
                (trans int_type, (call core.int_add, z1, nk), (call core.int_add, one, nk), nsk, e1,
                    (call order_laws.int_add_nonneg_add, (call core.nat_succ, (decl core.nat_zero)), index_term))))
    }));
                let succ_lt = (expr |builder: &Builder<'_>, left_term: TermHandle, bv: TermHandle, hlt: TermHandle| kernel_term!(builder, {
                    let one = (decl core.int_one);
                    (call order_laws.int_add_monotone_both,
                        (call core.int_add, (call core.int_nonneg, left_term), one),
                        (call core.int_nonneg, bv),
                        one,
                        one,
                        hlt,
                        (call order_laws.int_le_refl, one))
                }));
                (lam [x: nat_type] {
                    let mx = (lam [x_: nat_type]
                        (pi [y: nat_type] {
                            let nx = (call core.int_nonneg, (var x_));
                            let ny = (call core.int_nonneg, (var y));
                            (arrow (arrow (call core.int_lt, nx, ny), empty), (arrow (call core.int_lt, ny, nx), empty),
                                (id nat_type, (var x_), (var y)))
                        }));
                    let cx0 = (lam [y: nat_type] {
                        let my = (lam [y_: nat_type] {
                            let ny = (call core.int_nonneg, (var y_));
                            (arrow (arrow (call core.int_lt, (decl core.int_zero), ny), empty),
                                (arrow (call core.int_lt, ny, (decl core.int_zero)), empty),
                                (id nat_type, (decl core.nat_zero), (var y_)))
                        });
                        let cy0 = (lam [
                            _1: (arrow (call core.int_lt, (decl core.int_zero), (decl core.int_zero)), empty),
                            _2: (arrow (call core.int_lt, (decl core.int_zero), (decl core.int_zero)), empty),
                        ]
                            (refl nat_type, (decl core.nat_zero)));
                        let cys = (lam ["y'": nat_type] {
                            let ih_ty = {
                                let ny = (call core.int_nonneg, (var "y'"));
                                (arrow (arrow (call core.int_lt, (decl core.int_zero), ny), empty),
                                    (arrow (call core.int_lt, ny, (decl core.int_zero)), empty),
                                    (id nat_type, (decl core.nat_zero), (var "y'")))
                            };
                            (lam [
                                _ihy: ih_ty,
                                hxy: (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var "y'")))),
                                    empty),
                                _hyx: (arrow (call core.int_lt, (call core.int_nonneg, (call core.nat_succ, (var "y'"))), (decl core.int_zero)),
                                    empty),
                            ] {
                                let absurd = (apply (var hxy), (expr zero_lt_succ(builder, kernel_term!(builder, (var "y'")))));
                                (empty_eliminate (id nat_type, (decl core.nat_zero), (call core.nat_succ, (var "y'"))), absurd)
                            })
                        });
                        (apply nrec, my, cy0, cys, (var y))
                    });
                    let cxs = (lam ["x'": nat_type] {
                        let ih_ty = (pi [y: nat_type] {
                            let nx = (call core.int_nonneg, (var "x'"));
                            let ny = (call core.int_nonneg, (var y));
                            (arrow (arrow (call core.int_lt, nx, ny), empty), (arrow (call core.int_lt, ny, nx), empty),
                                (id nat_type, (var "x'"), (var y)))
                        });
                        (lam [ihx: ih_ty, y: nat_type] {
                            let my = (lam [y_: nat_type] {
                                let sx = (call core.nat_succ, (var "x'"));
                                let nsx = (call core.int_nonneg, sx);
                                let ny = (call core.int_nonneg, (var y_));
                                (arrow (arrow (call core.int_lt, nsx, ny), empty), (arrow (call core.int_lt, ny, nsx), empty),
                                    (id nat_type, sx, (var y_)))
                            });
                            let cy0 = (lam [
                                _hxy: (arrow (call core.int_lt, (call core.int_nonneg, (call core.nat_succ, (var "x'"))), (decl core.int_zero)),
                                    empty),
                                hyx: (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (call core.nat_succ, (var "x'")))),
                                    empty),
                            ] {
                                let absurd = (apply (var hyx), (expr zero_lt_succ(builder, kernel_term!(builder, (var "x'")))));
                                (empty_eliminate (id nat_type, (call core.nat_succ, (var "x'")), (decl core.nat_zero)), absurd)
                            });
                            let cys = (lam ["y'": nat_type] {
                                let sx = (call core.nat_succ, (var "x'"));
                                let nsx = (call core.int_nonneg, sx);
                                let ih_y = (arrow (arrow (call core.int_lt, nsx, (call core.int_nonneg, (var "y'"))), empty),
                                    (arrow (call core.int_lt, (call core.int_nonneg, (var "y'")), nsx), empty),
                                    (id nat_type, sx, (var "y'")));
                                (lam [
                                    _ihy: ih_y,
                                    hxy: (arrow
                                        (call core.int_lt, (call core.int_nonneg, (call core.nat_succ, (var "x'"))),
                                            (call core.int_nonneg, (call core.nat_succ, (var "y'")))),
                                        empty),
                                    hyx: (arrow
                                        (call core.int_lt, (call core.int_nonneg, (call core.nat_succ, (var "y'"))),
                                            (call core.int_nonneg, (call core.nat_succ, (var "x'")))),
                                        empty),
                                ] {
                                    let nxp = (call core.int_nonneg, (var "x'"));
                                    let nyp = (call core.int_nonneg, (var "y'"));
                                    let h1 = (lam [hlt: (call core.int_lt, nxp, nyp)]
                                        (apply (var hxy),
                                            (expr succ_lt(
                                                                    builder,
                                                                    kernel_term!(builder, (var "x'")),
                                                                    kernel_term!(builder, (var "y'")),
                                                                    kernel_term!(builder, (var hlt)),
                                                                ))));
                                    let lambda_term_2 = (lam [hlt: (call core.int_lt, nyp, nxp)]
                                        (apply (var hyx),
                                            (expr succ_lt(
                                                                    builder,
                                                                    kernel_term!(builder, (var "y'")),
                                                                    kernel_term!(builder, (var "x'")),
                                                                    kernel_term!(builder, (var hlt)),
                                                                ))));
                                    (cong nat_type, nat_type, (lam [_w: nat_type] (call core.nat_succ, (var _w))), (var "x'"), (var "y'"),
                                        (apply (var ihx), (var "y'"), h1, lambda_term_2))
                                })
                            });
                            (apply nrec, my, cy0, cys, (var y))
                        })
                    });
                    (apply nrec, mx, cx0, cxs, (var x))
                })
            }
        }?;

    // 8. nat_div_rem : Nat -> Nat -> NatPair  (counter with rollover!)
    let nat_div_rem = define_term! { arena, declarations,
        let nat_type = (decl core.nat);
        let nat_pair_type = (decl nat_pair_ty);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        let nprec = (decl_level np_rec, 0);
        (arrow (decl core.nat), (decl core.nat), (decl nat_pair_ty))
        := (lam [a: nat_type, b_: nat_type] {
            let cs = (lam ["_a'": nat_type, ih: nat_pair_type] {
                let br = (lam [q: nat_type, r: nat_type] {
                    let sr = (call core.nat_succ, (var r));
                    (case_two (lam [_: two] nat_pair_type), (call np_mk, (var q), sr),
                        (call np_mk, (call core.nat_succ, (var q)), (decl core.nat_zero)),
                        (call cmp.nat_eq_bool, sr, (var b_)))
                });
                (apply nprec, (lam [_: nat_pair_type] nat_pair_type), br, (var ih))
            });
            (apply nrec, (lam [_: nat_type] nat_pair_type), (call np_mk, (decl core.nat_zero), (decl core.nat_zero)), cs,
                (var a))
        })
    }?;

    // 9. nat_div_rem_spec :
    //    Π(a b : Nat). int_lt int_zero (NonNeg b) ->
    //      let MkNP q r = nat_div_rem a b in (q * b + r = a) × (r < b)
    let div_spec_ty = |builder: &Builder<'_>,
                       left_term: TermHandle,
                       bv: TermHandle,
                       pair: TermHandle| {
        let nat_type = builder.c0(core.nat);
        let int_type = builder.c0(core.int);
        let nat_pair_type = builder.c0(nat_pair_ty);
        let nprec1 = builder.c_level(np_rec, 1);
        builder.apps(
            nprec1,
            &[
                builder.lam("_", nat_pair_type, |builder| builder.type_n(0)),
                builder.lam("q", nat_type, |builder| {
                    builder.lam("r", nat_type, |builder| {
                        let a2 = builder.shift(left_term, 0, 2);
                        let b2 = builder.shift(bv, 0, 2);
                        let nq = builder.app1(core.int_nonneg, builder.var("q"));
                        let nr = builder.app1(core.int_nonneg, builder.var("r"));
                        let na = builder.app1(core.int_nonneg, a2);
                        let nb = builder.app1(core.int_nonneg, b2);
                        builder.sigma(
                            "_1",
                            builder.id(
                                int_type,
                                builder.app2(core.int_add, builder.app2(core.int_mul, nq, nb), nr),
                                na,
                            ),
                            |builder| {
                                builder.app2(
                                    core.int_lt,
                                    builder.shift(nr, 0, 1),
                                    builder.shift(nb, 0, 1),
                                )
                            },
                        )
                    })
                }),
                pair,
            ],
        )
    };

    let nat_div_rem_spec = define_theorem! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let two = (two);
        let nrec = (decl_level core.nat_rec, 0);
        let nprec = (decl_level np_rec, 0);
        [a: nat_type, b_: nat_type]
        => {
            let left_term = (var a);
            let bv = (var b_);
            (arrow (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, bv)),
                (expr div_spec_ty(builder, left_term, bv, kernel_term!(builder, (call nat_div_rem, left_term, bv)))))
        }
        := (lam [hb: (call core.int_lt, (decl core.int_zero), (call core.int_nonneg, (var b_)))] {
            let mn = (lam [a_: nat_type]
                (expr div_spec_ty(
                                    builder,
                                    kernel_term!(builder, (var a_)),
                                    kernel_term!(builder, (var b_)),
                                    kernel_term!(builder, (call nat_div_rem, (var a_), (var b_))),
                                )));
            let cz = {
                let nb = (call core.int_nonneg, (var b_));
                let zero_int = (decl core.int_zero);
                (pair
                    (trans int_type, (call core.int_add, (call core.int_mul, zero_int, nb), zero_int),
                        (call core.int_mul, zero_int, nb), zero_int,
                        (call order_laws.int_add_zero_right, (call core.int_mul, zero_int, nb)),
                        (call mul_laws.int_mul_zero_left, nb)),
                    (var hb))
            };
            let cs = (lam ["a'": nat_type] {
                let ih_ty = (expr div_spec_ty(
                                    builder,
                                    kernel_term!(builder, (var "a'")),
                                    kernel_term!(builder, (var b_)),
                                    kernel_term!(builder, (call nat_div_rem, (var "a'"), (var b_))),
                                ));
                (lam [ih: ih_ty] {
                    let mnp = (lam [p_: nat_pair_type] {
                        let p_ = (var p_);
                        let ap = (var "a'");
                        let bv = (var b_);
                        let step_p = (apply nprec, (lam [_: nat_pair_type] nat_pair_type),
                            (lam [q: nat_type, r: nat_type] {
                                let sr = (call core.nat_succ, (var r));
                                (case_two (lam [_: two] nat_pair_type), (call np_mk, (var q), sr),
                                    (call np_mk, (call core.nat_succ, (var q)), (decl core.nat_zero)),
                                    (call cmp.nat_eq_bool, sr, (var b_)))
                            }),
                            p_);
                        (arrow (expr div_spec_ty(builder, ap, bv, p_)),
                            (expr div_spec_ty(builder, kernel_term!(builder, (call core.nat_succ, ap)), bv, step_p)))
                    });
                    let br = (lam [q: nat_type, r: nat_type] {
                        let ap = (var "a'");
                        let bv = (var b_);
                        let p_qr = (call np_mk, (var q), (var r));
                        (lam [hqr: (expr div_spec_ty(builder, ap, bv, p_qr))] {
                            let sr = (call core.nat_succ, (var r));
                            let eq_b = (call cmp.nat_eq_bool, sr, (var b_));
                            let mt = (lam [fl: two] {
                                let next_pair = (case_two (lam [_: two] nat_pair_type), (call np_mk, (var q), (shift sr, 0, 1)),
                                    (call np_mk, (call core.nat_succ, (var q)), (decl core.nat_zero)), (var fl));
                                (arrow (id two, (shift eq_b, 0, 1), (var fl)),
                                    (expr div_spec_ty(
                                                            builder,
                                                            kernel_term!(builder, (call core.nat_succ, (var "a'"))),
                                                            kernel_term!(builder, (var b_)),
                                                            next_pair,
                                                        )))
                            });
                            let br0 = (lam [hf: (id two, eq_b, (two_zero))] {
                                let nr = (call core.int_nonneg, (var r));
                                let qb = (call core.int_mul, (call core.int_nonneg, (var q)), (call core.int_nonneg, (var b_)));
                                let e2 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_add, qb, nr),
                                    (call core.int_nonneg, (var "a'")), (fst (var hqr)));
                                (pair
                                    (trans int_type, (call core.int_add, qb, (call core.int_nonneg, (call core.nat_succ, (var r)))),
                                        (call core.int_succ, (call core.int_add, qb, nr)),
                                        (call core.int_nonneg, (call core.nat_succ, (var "a'"))),
                                        (call order_laws.int_add_succ_right, qb, nr), e2),
                                    (call nat_le_neq_to_lt, (call core.nat_succ, (var r)), (var b_), (snd (var hqr)), (var hf)))
                            });
                            let br1 = (lam [ht: (id two, eq_b, (two_one))] {
                                let nq = (call core.int_nonneg, (var q));
                                let nsq = (call core.int_nonneg, (call core.nat_succ, (var q)));
                                let nr = (call core.int_nonneg, (var r));
                                let nsr = (call core.int_nonneg, (call core.nat_succ, (var r)));
                                let nb = (call core.int_nonneg, (var b_));
                                let qb = (call core.int_mul, nq, nb);
                                let nsr_eq_nb = (cong nat_type, int_type, (lam [_w: nat_type] (call core.int_nonneg, (var _w))), (call core.nat_succ, (var r)),
                                    (var b_),
                                    (call cmp.nat_eq_bool_true_to_eq, (call core.nat_succ, (var r)), (var b_), (var ht)));
                                let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (shift qb, 0, 1), (var _w))), nb, nsr,
                                    (sym int_type, nsr, nb, nsr_eq_nb));
                                let congruence_proof_5 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_add, qb, nr),
                                    (call core.int_nonneg, (var "a'")), (fst (var hqr)));
                                (pair
                                    (trans_chain int_type, (call core.int_add, (call core.int_mul, nsq, nb), (decl core.int_zero)),
                                        [(call core.int_mul, nsq, nb), (call order_laws.int_add_zero_right, (call core.int_mul, nsq, nb))],
                                        [(call core.int_add, qb, nb), (call mul_laws.int_mul_succ_left, nq, nb)],
                                        [(call core.int_add, qb, nsr), congruence_proof_3],
                                        [(call core.int_succ, (call core.int_add, qb, nr)), (call order_laws.int_add_succ_right, qb, nr)],
                                        [(call core.int_nonneg, (call core.nat_succ, (var "a'"))), congruence_proof_5]),
                                    (var hb))
                            });
                            (apply (case_two mt, br0, br1, eq_b), (refl two, eq_b))
                        })
                    });
                    (apply nprec, mnp, br, (call nat_div_rem, (var "a'"), (var b_)), (var ih))
                })
            });
            (apply nrec, mn, cz, cs, (var a))
        })
    }?;

    // 10. div_no_lt :
    //     Π(b q1 r1 q2 r2 : Nat). q1*b + r1 = q2*b + r2 -> r1 < b -> q1 < q2 -> Empty
    let div_no_lt = define_theorem! { arena, declarations,
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let empty = (empty);
        [b_: nat_type, q1: nat_type, r1: nat_type, q2: nat_type, r2: nat_type]
        => {
            let nb = (call core.int_nonneg, (var b_));
            let nq1 = (call core.int_nonneg, (var q1));
            let nr1 = (call core.int_nonneg, (var r1));
            let nq2 = (call core.int_nonneg, (var q2));
            (arrow
                (id int_type, (call core.int_add, (call core.int_mul, nq1, nb), nr1),
                    (call core.int_add, (call core.int_mul, nq2, nb), (call core.int_nonneg, (var r2)))),
                (call core.int_lt, nr1, nb), (call core.int_lt, nq1, nq2), empty)
        }
        := {
            let nb = (call core.int_nonneg, (var b_));
            (lam [
                heq: (id int_type,
                    (call core.int_add, (call core.int_mul, (call core.int_nonneg, (var q1)), nb), (call core.int_nonneg, (var r1))),
                    (call core.int_add, (call core.int_mul, (call core.int_nonneg, (var q2)), nb), (call core.int_nonneg, (var r2)))),
                hr1: (call core.int_lt, (call core.int_nonneg, (var r1)), (call core.int_nonneg, (var b_))),
                hqq: (call core.int_lt, (call core.int_nonneg, (var q1)), (call core.int_nonneg, (var q2))),
            ] {
                let nb = (call core.int_nonneg, (var b_));
                let nq1 = (call core.int_nonneg, (var q1));
                let nr1 = (call core.int_nonneg, (var r1));
                let nq2 = (call core.int_nonneg, (var q2));
                let nr2 = (call core.int_nonneg, (var r2));
                let one = (decl core.int_one);
                let q1b = (call core.int_mul, nq1, nb);
                let q2b = (call core.int_mul, nq2, nb);
                let lhs = (call core.int_add, q1b, nr1);
                let right_term = (call core.int_add, q2b, nr2);
                let p1_le = (call order_laws.int_add_monotone_both, q1b, q1b, (call core.int_add, nr1, one), nb,
                    (call order_laws.int_le_refl, q1b), (var hr1));
                let p1 = (call order_laws.int_le_subst_left, (call core.int_add, q1b, (call core.int_add, nr1, one)),
                    (call core.int_add, lhs, one), (call core.int_add, q1b, nb),
                    (sym int_type, (call core.int_add, lhs, one), (call core.int_add, q1b, (call core.int_add, nr1, one)),
                        (call order_laws.int_add_assoc, q1b, nr1, one)),
                    p1_le);
                let eq_succ = (sym int_type, (call core.int_mul, (call core.int_succ, nq1), nb), (call core.int_add, q1b, nb),
                    (call mul_laws.int_mul_succ_left, nq1, nb));
                let p1b = (call order_laws.int_lt_subst_right, lhs, (call core.int_add, q1b, nb),
                    (call core.int_mul, (call core.int_add, nq1, one), nb), eq_succ, p1);
                let p3_raw = (call order_laws.int_add_monotone_both, q2b, q2b, (decl core.int_zero), nr2, (call order_laws.int_le_refl, q2b),
                    (call nat_nonneg, (var r2)));
                let p3 = (call order_laws.int_le_subst_left, (call core.int_add, q2b, (decl core.int_zero)), q2b, right_term,
                    (call order_laws.int_add_zero_right, q2b), p3_raw);
                let multi_argument_application_23 = (call order_laws.int_le_trans, (call core.int_mul, (call core.int_add, nq1, one), nb), q2b, right_term,
                    (call mul_laws.int_mul_le_mono_right, (call core.int_add, nq1, one), nq2, nb, (call nat_nonneg, (var b_)),
                        (var hqq)),
                    p3);
                let lt_self = (call order_laws.int_lt_subst_right, lhs, right_term, lhs, (sym int_type, lhs, right_term, (var heq)),
                    (call order_laws.int_lt_le_trans, lhs, (call core.int_mul, (call core.int_add, nq1, one), nb), right_term, p1b, multi_argument_application_23));
                (call order_laws.int_lt_irrefl, lhs, lt_self)
            })
        }
    }?;

    // 11. nat_div_rem_unique :
    //     Π(a b q r : Nat). q*b + r = a -> r < b -> Id NatPair (nat_div_rem a b) (MkNP q r)
    let nat_div_rem_unique = define_theorem! { arena, declarations, |builder|
        let nat_type = (decl core.nat);
        let int_type = (decl core.int);
        let nat_pair_type = (decl nat_pair_ty);
        let nprec = (decl_level np_rec, 0);
        [a: nat_type, b_: nat_type, q: nat_type, r: nat_type]
        => {
            let nb = (call core.int_nonneg, (var b_));
            let nr = (call core.int_nonneg, (var r));
            (arrow
                (id int_type, (call core.int_add, (call core.int_mul, (call core.int_nonneg, (var q)), nb), nr),
                    (call core.int_nonneg, (var a))),
                (call core.int_lt, nr, nb),
                (id nat_pair_type, (call nat_div_rem, (var a), (var b_)), (call np_mk, (var q), (var r))))
        }
        := (lam [
            heq: (id int_type,
                (call core.int_add, (call core.int_mul, (call core.int_nonneg, (var q)), (call core.int_nonneg, (var b_))),
                    (call core.int_nonneg, (var r))),
                (call core.int_nonneg, (var a))),
            hr: (call core.int_lt, (call core.int_nonneg, (var r)), (call core.int_nonneg, (var b_))),
        ] {
            let hb = (call order_laws.int_le_lt_trans, (decl core.int_zero), (call core.int_nonneg, (var r)),
                (call core.int_nonneg, (var b_)), (call nat_nonneg, (var r)), (var hr));
            let mnp = (lam [p_: nat_pair_type]
                (arrow
                    (expr div_spec_ty(
                                                    builder,
                                                    kernel_term!(builder, (var a)),
                                                    kernel_term!(builder, (var b_)),
                                                    kernel_term!(builder, (var p_)),
                                                )),
                    (id nat_pair_type, (var p_), (call np_mk, (var q), (var r)))));
            let br = (lam [q0: nat_type, r0: nat_type] {
                let p0 = (call np_mk, (var q0), (var r0));
                (lam [
                    h0: (expr div_spec_ty(builder, kernel_term!(builder, (var a)), kernel_term!(builder, (var b_)), p0)),
                ] {
                    let na = (call core.int_nonneg, (var a));
                    let nb = (call core.int_nonneg, (var b_));
                    let nq0 = (call core.int_nonneg, (var q0));
                    let nr0 = (call core.int_nonneg, (var r0));
                    let nq = (call core.int_nonneg, (var q));
                    let nr = (call core.int_nonneg, (var r));
                    let sum0 = (call core.int_add, (call core.int_mul, nq0, nb), nr0);
                    let sum1 = (call core.int_add, (call core.int_mul, nq, nb), nr);
                    let transitivity_proof_01 = (trans int_type, sum0, na, sum1, (fst (var h0)), (sym int_type, sum1, na, (var heq)));
                    let eq_q = (call nat_eq_from_not_lt, (var q0), (var q),
                        (call div_no_lt, (var b_), (var q0), (var r0), (var q), (var r), transitivity_proof_01, (snd (var h0))),
                        (call div_no_lt, (var b_), (var q), (var r), (var q0), (var r0), (sym int_type, sum0, sum1, transitivity_proof_01), (var hr)));
                    let qb_eq = (cong nat_type, int_type,
                        (lam [_w: nat_type]
                            (call core.int_mul, (call core.int_nonneg, (var _w)), (call core.int_nonneg, (var b_)))),
                        (var q0), (var q), eq_q);
                    let eq_r = (call int_nonneg_inj, (var r0), (var r),
                        (call int_add_cancel_left, (call core.int_mul, nq, nb), nr0, nr,
                            (trans int_type, (call core.int_add, (call core.int_mul, nq, nb), nr0), sum0, sum1,
                                (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (var _w), (shift nr0, 0, 1))),
                                    (call core.int_mul, nq, nb), (call core.int_mul, nq0, nb),
                                    (sym int_type, (call core.int_mul, nq0, nb), (call core.int_mul, nq, nb), qb_eq)),
                                transitivity_proof_01)));
                    (trans nat_pair_type, (call np_mk, (var q0), (var r0)), (call np_mk, (var q), (var r0)),
                        (call np_mk, (var q), (var r)),
                        (cong nat_type, nat_pair_type, (lam [_w: nat_type] (call np_mk, (var _w), (var r0))), (var q0), (var q), eq_q),
                        (cong nat_type, nat_pair_type, (lam [_w: nat_type] (call np_mk, (var q), (var _w))), (var r0), (var r), eq_r))
                })
            });
            (apply nprec, mnp, br, (call nat_div_rem, (var a), (var b_)), (call nat_div_rem_spec, (var a), (var b_), hb))
        })
    }?;

    Some(NatDivOps {
        nat_pair_ty,
        np_mk,
        np_rec,
        bin_div_rem_ty,
        bin_div_rem_mk,
        bin_div_rem_rec,
        int_nonneg_inj,
        int_add_cancel_left,
        nat_nonneg,
        nat_le_neq_to_lt,
        nat_eq_from_not_lt,
        nat_div_rem,
        nat_div_rem_unique,
    })
}

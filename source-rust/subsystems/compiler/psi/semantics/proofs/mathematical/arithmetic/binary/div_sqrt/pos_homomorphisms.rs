// Emits `pos_to_nat` and the `BinPos -> Int` arithmetic homomorphisms (`succ`, `add`,
// `mul`, and positivity) needed to transport binary equations to unary `Int`.

use super::*;

pub(super) struct PosHomomorphisms {
    pub(super) pos_to_nat: u32, // Structural conversion `BinPos -> Nat` (`2*ih` / `S (2*ih)`).
    pub(super) pos_to_nat_eq_int: u32, // `NonNeg (pos_to_nat a) = pos_to_int a`.
    pub(super) pos_to_int_add: u32,
    pub(super) pos_to_int_mul: u32,
    pub(super) pos_to_int_pos: u32, // `0 < pos_to_int a` for all `a : BinPos`.
}

pub(super) fn emit_pos_homomorphisms(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    core: IntegerCore,
    order_laws: IntegerOrderLaws,
    mul_laws: IntegerMulLaws,
    binary_add_laws: IntegerBinaryAddLaws,
    ops: BinaryOps,
    arith: BinaryArithOps,
    bridge: BinaryIntBridge,
) -> Option<PosHomomorphisms> {
    // 17. Binary-to-Int homomorphisms (`pos_to_nat`, `pos_to_int_succ`, `pos_to_int_add`, `pos_to_int_mul`, `pos_lt_to_int_lt`, `pos_le_to_int_le`)
    let pos_to_nat = define_term! { arena, declarations,
        let bin_pos_type = (decl ops.bin_pos);
        let nat_type = (decl core.nat);
        let prec = (decl_level ops.pos_rec, 0);
        (arrow (decl ops.bin_pos), (decl core.nat))
        := (lam [a: bin_pos_type] {
            let c0 = (lam [_r: bin_pos_type, ih: nat_type] (call core.nat_double, (var ih)));
            let cx1 = (lam [_r: bin_pos_type, ih: nat_type] (call core.nat_succ, (call core.nat_double, (var ih))));
            (apply prec, (lam [_: bin_pos_type] nat_type), (call core.nat_succ, (decl core.nat_zero)), c0, cx1, (var a))
        })
    }?;

    let pos_to_nat_eq_int = define_term! { arena, declarations, |builder|
            let int_type = (decl core.int);
            let bin_pos_type = (decl ops.bin_pos);
            let prec = (decl_level ops.pos_rec, 0);
            (pi [a: (decl ops.bin_pos)]
                (id int_type, (call core.int_nonneg, (call pos_to_nat, (var a))), (call bridge.pos_to_int, (var a))))
            := (lam [a: bin_pos_type] {
                let motive = (lam [a_: bin_pos_type]
                    (id int_type, (call core.int_nonneg, (call pos_to_nat, (var a_))), (call bridge.pos_to_int, (var a_))));
                let step = (expr |builder: &Builder<'_>, operation: u32| kernel_term!(builder, (lam [
        r: bin_pos_type,
        ih: (id int_type, (call core.int_nonneg, (call pos_to_nat, (var r))), (call bridge.pos_to_int, (var r))),
    ]
        (cong int_type, int_type, (lam [_w: int_type] (call operation, (var _w))),
            (call core.int_nonneg, (call pos_to_nat, (var r))), (call bridge.pos_to_int, (var r)), (var ih)))));
                (apply prec, motive, (refl int_type, (decl core.int_one)), (expr step(builder, core.int_double)),
                    (expr step(builder, core.int_odd)), (var a))
            })
        }?;

    // Helpers instantiating `IntegerBinaryAddLaws` at exact expressions via `Refl`.
    let succ_double = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_double(builder, core, binary_add_laws, value_term)
    };
    let succ_odd = |builder: &Builder<'_>, value_term: TermHandle| {
        super::succ_odd(builder, core, binary_add_laws, value_term)
    };
    let add_dd = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let dx = builder.app1(core.int_double, value_term);
        let dy = builder.app1(core.int_double, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let dxy = builder.app1(core.int_double, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_dd),
            &[
                dx,
                dy,
                dxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, dx),
                builder.refl(int_type, dy),
                builder.refl(int_type, dxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_do = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let dx = builder.app1(core.int_double, value_term);
        let oy = builder.app1(core.int_odd, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let oxy = builder.app1(core.int_odd, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_do),
            &[
                dx,
                oy,
                oxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, dx),
                builder.refl(int_type, oy),
                builder.refl(int_type, oxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_od = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let ox = builder.app1(core.int_odd, value_term);
        let dy = builder.app1(core.int_double, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let oxy = builder.app1(core.int_odd, xy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_od),
            &[
                ox,
                dy,
                oxy,
                value_term,
                right_term,
                xy,
                builder.refl(int_type, ox),
                builder.refl(int_type, dy),
                builder.refl(int_type, oxy),
                builder.refl(int_type, xy),
            ],
        )
    };
    let add_oo = |builder: &Builder<'_>, value_term: TermHandle, right_term: TermHandle| {
        let int_type = builder.c0(core.int);
        let ox = builder.app1(core.int_odd, value_term);
        let oy = builder.app1(core.int_odd, right_term);
        let xy = builder.app2(core.int_add, value_term, right_term);
        let sxy = builder.app1(core.int_succ, xy);
        let dsxy = builder.app1(core.int_double, sxy);
        builder.apps(
            builder.c0(binary_add_laws.int_add_oo),
            &[
                ox,
                oy,
                dsxy,
                value_term,
                right_term,
                xy,
                sxy,
                builder.refl(int_type, ox),
                builder.refl(int_type, oy),
                builder.refl(int_type, dsxy),
                builder.refl(int_type, xy),
                builder.refl(int_type, sxy),
            ],
        )
    };

    let pos_to_int_succ = define_term! { arena, declarations, |builder|
        let int_type = (decl core.int);
        let bin_pos_type = (decl ops.bin_pos);
        let prec = (decl_level ops.pos_rec, 0);
        (pi [a: (decl ops.bin_pos)]
            (id int_type, (call bridge.pos_to_int, (call arith.pos_succ, (var a))),
                (call core.int_succ, (call bridge.pos_to_int, (var a)))))
        := (lam [a: bin_pos_type] {
            let motive = (lam [a_: bin_pos_type]
                (id int_type, (call bridge.pos_to_int, (call arith.pos_succ, (var a_))),
                    (call core.int_succ, (call bridge.pos_to_int, (var a_)))));
            let c0 = (lam [r: bin_pos_type] {
                let induction_hypothesis_type = (id int_type, (call bridge.pos_to_int, (call arith.pos_succ, (var r))),
                    (call core.int_succ, (call bridge.pos_to_int, (var r))));
                (lam [_ih: induction_hypothesis_type] {
                    let pr = (call bridge.pos_to_int, (var r));
                    (sym int_type, (call core.int_succ, (call core.int_double, pr)), (call core.int_odd, pr),
                        (expr succ_double(builder, pr)))
                })
            });
            let cx1 = (lam [r: bin_pos_type] {
                let induction_hypothesis_type = (id int_type, (call bridge.pos_to_int, (call arith.pos_succ, (var r))),
                    (call core.int_succ, (call bridge.pos_to_int, (var r))));
                (lam [ih: induction_hypothesis_type] {
                    let pr = (call bridge.pos_to_int, (var r));
                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                        (call bridge.pos_to_int, (call arith.pos_succ, (var r))), (call core.int_succ, pr),
                        (var ih));
                    let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pr)), (call core.int_double, (call core.int_succ, pr)),
                        (expr succ_odd(builder, pr)));
                    (trans int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_succ, (var r)))),
                        (call core.int_double, (call core.int_succ, pr)),
                        (call core.int_succ, (call core.int_odd, pr)), e1, e2)
                })
            });
            (apply prec, motive, (refl int_type, (call core.int_succ, (decl core.int_one))), c0, cx1, (var a))
        })
    }?;

    // 18. pos_to_int_add_pair :
    //     Π(x : BinPos). (Π(y : BinPos). pos_to_int(pos_add x y) = pos_to_int x + pos_to_int y)
    //                  × (Π(y : BinPos). pos_to_int(pos_add_carry x y) = succ (pos_to_int x + pos_to_int y))
    let pos_to_int_add_pair = define_term! { arena, declarations, |builder|
            let bin_pos_type = (decl ops.bin_pos);
            let int_type = (decl core.int);
            let prec = (decl_level ops.pos_rec, 0);
            (pi [x: bin_pos_type]
                (sigma [
                    _1: (pi [y: bin_pos_type]
                        (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (var x), (var y))),
                            (call core.int_add, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y))))),
                ]
                    (pi [y: bin_pos_type]
                        (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (var x), (var y))),
                            (call core.int_succ, (call core.int_add, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y))))))))
            := {
                let pair_prop = (expr |builder: &Builder<'_>, value_term: TermHandle| kernel_term!(builder, (sigma [
        _1: (pi [y: bin_pos_type] {
            let x1 = (shift value_term, 0, 1);
            (id int_type, (call bridge.pos_to_int, (call arith.pos_add, x1, (var y))),
                (call core.int_add, (call bridge.pos_to_int, x1), (call bridge.pos_to_int, (var y))))
        }),
    ]
        (pi [y: bin_pos_type] {
            let shifted_term_2 = (shift value_term, 0, 2);
            (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, shifted_term_2, (var y))),
                (call core.int_succ, (call core.int_add, (call bridge.pos_to_int, shifted_term_2), (call bridge.pos_to_int, (var y)))))
        }))));
                let add_one_l = (expr |builder: &Builder<'_>, bin_int_term: TermHandle| kernel_term!(builder, {
        let one = (decl core.int_one);
        (trans int_type, (call core.int_add, one, bin_int_term), (call core.int_add, bin_int_term, one),
            (call core.int_succ, bin_int_term), (call order_laws.int_add_comm, one, bin_int_term),
            (refl int_type, (call core.int_succ, bin_int_term)))
    }));
                let add_one_r_sym = (expr |builder: &Builder<'_>, bin_int_term: TermHandle| kernel_term!(builder, (refl int_type, (call core.int_succ, bin_int_term))));
                (lam [x: bin_pos_type] {
                    let mx = (lam [x_: bin_pos_type] (expr pair_prop(builder, kernel_term!(builder, (var x_)))));
                    let c1 = {
                        let p_add = (lam [y: bin_pos_type] {
                            let py = (call bridge.pos_to_int, (var y));
                            (trans int_type, (call bridge.pos_to_int, (call arith.pos_succ, (var y))), (call core.int_succ, py),
                                (call core.int_add, (decl core.int_one), py), (call pos_to_int_succ, (var y)),
                                (sym int_type, (call core.int_add, (decl core.int_one), py), (call core.int_succ, py),
                                    (expr add_one_l(builder, py))))
                        });
                        let p_car = (lam [y: bin_pos_type] {
                            let my = (lam [y_: bin_pos_type]
                                (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (decl ops.pos_one), (var y_))),
                                    (call core.int_succ, (call core.int_add, (decl core.int_one), (call bridge.pos_to_int, (var y_))))));
                            let y0 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (decl ops.pos_one), (var b_))),
                                    (call core.int_succ, (call core.int_add, (decl core.int_one), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let dpb = (call core.int_double, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_succ, (var b_))),
                                        (call core.int_succ, pb), (call pos_to_int_succ, (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pb)), (call core.int_double, (call core.int_succ, pb)),
                                        (expr succ_odd(builder, pb)));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_odd, pb),
                                        (call core.int_succ, dpb),
                                        (sym int_type, (call core.int_succ, dpb), (call core.int_odd, pb), (expr succ_double(builder, pb))));
                                    let e4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_succ, dpb),
                                        (call core.int_add, (decl core.int_one), dpb),
                                        (sym int_type, (call core.int_add, (decl core.int_one), dpb), (call core.int_succ, dpb),
                                            (expr add_one_l(builder, dpb))));
                                    (trans_chain int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_succ, (var b_)))),
                                        [(call core.int_double, (call core.int_succ, pb)), e1],
                                        [(call core.int_succ, (call core.int_odd, pb)), e2],
                                        [(call core.int_succ, (call core.int_succ, dpb)), congruence_proof_3],
                                        [(call core.int_succ, (call core.int_add, (decl core.int_one), dpb)), e4])
                                })
                            });
                            let yx1 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (decl ops.pos_one), (var b_))),
                                    (call core.int_succ, (call core.int_add, (decl core.int_one), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let opb = (call core.int_odd, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_succ, (var b_))),
                                        (call core.int_succ, pb), (call pos_to_int_succ, (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_double, (call core.int_succ, pb))),
                                        (call core.int_odd, (call core.int_succ, pb)),
                                        (expr succ_double(builder, kernel_term!(builder, (call core.int_succ, pb)))));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))),
                                        (call core.int_double, (call core.int_succ, pb)), (call core.int_succ, opb),
                                        (sym int_type, (call core.int_succ, opb), (call core.int_double, (call core.int_succ, pb)),
                                            (expr succ_odd(builder, pb))));
                                    let e4 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_succ, opb),
                                        (call core.int_add, (decl core.int_one), opb),
                                        (sym int_type, (call core.int_add, (decl core.int_one), opb), (call core.int_succ, opb),
                                            (expr add_one_l(builder, opb))));
                                    (trans_chain int_type, (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_succ, (var b_)))),
                                        [(call core.int_odd, (call core.int_succ, pb)), e1],
                                        [(call core.int_succ, (call core.int_double, (call core.int_succ, pb))), e2],
                                        [(call core.int_succ, (call core.int_succ, opb)), congruence_proof_3],
                                        [(call core.int_succ, (call core.int_add, (decl core.int_one), opb)), e4])
                                })
                            });
                            (apply prec, my,
                                (refl int_type, (call core.int_succ, (call core.int_add, (decl core.int_one), (decl core.int_one)))),
                                y0, yx1, (var y))
                        });
                        (ascribe (expr pair_prop(builder, kernel_term!(builder, (decl ops.pos_one)))), (pair p_add, p_car))
                    };
                    let c0 = (lam [a: bin_pos_type, ih: (expr pair_prop(builder, kernel_term!(builder, (var a))))] {
                        let p_add = (lam [y: bin_pos_type] {
                            let my = (lam [y_: bin_pos_type] {
                                let xa = (call ops.pos_x0, (var a));
                                (id int_type, (call bridge.pos_to_int, (call arith.pos_add, xa, (var y_))),
                                    (call core.int_add, (call bridge.pos_to_int, xa), (call bridge.pos_to_int, (var y_))))
                            });
                            let y1 = {
                                let pa = (call bridge.pos_to_int, (var a));
                                let dpa = (call core.int_double, pa);
                                (trans int_type, (call core.int_odd, pa), (call core.int_succ, dpa),
                                    (call core.int_add, dpa, (decl core.int_one)),
                                    (sym int_type, (call core.int_succ, dpa), (call core.int_odd, pa), (expr succ_double(builder, pa))),
                                    (expr add_one_r_sym(builder, dpa)))
                            };
                            let y0 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (call ops.pos_x0, (var a)), (var b_))),
                                    (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x0, (var a))), (call bridge.pos_to_int, (var b_))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_))),
                                        (call core.int_add, pa, pb), (apply (fst (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_add, (call core.int_double, pa), (call core.int_double, pb)),
                                        (call core.int_double, (call core.int_add, pa, pb)),
                                        (expr add_dd(builder, pa, pb)));
                                    (trans int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_)))),
                                        (call core.int_double, (call core.int_add, pa, pb)),
                                        (call core.int_add, (call core.int_double, pa), (call core.int_double, pb)),
                                        e1, e2)
                                })
                            });
                            let yx1 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (call ops.pos_x0, (var a)), (var b_))),
                                    (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x0, (var a))), (call bridge.pos_to_int, (var b_))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_))),
                                        (call core.int_add, pa, pb), (apply (fst (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_add, (call core.int_double, pa), (call core.int_odd, pb)),
                                        (call core.int_odd, (call core.int_add, pa, pb)),
                                        (expr add_do(builder, pa, pb)));
                                    (trans int_type, (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_)))),
                                        (call core.int_odd, (call core.int_add, pa, pb)),
                                        (call core.int_add, (call core.int_double, pa), (call core.int_odd, pb)), e1,
                                        e2)
                                })
                            });
                            (apply prec, my, y1, y0, yx1, (var y))
                        });
                        let p_car = (lam [y: bin_pos_type] {
                            let my = (lam [y_: bin_pos_type] {
                                let xa = (call ops.pos_x0, (var a));
                                (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, xa, (var y_))),
                                    (call core.int_succ, (call core.int_add, (call bridge.pos_to_int, xa), (call bridge.pos_to_int, (var y_)))))
                            });
                            let y1 = {
                                let pa = (call bridge.pos_to_int, (var a));
                                let dpa = (call core.int_double, pa);
                                let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                    (call bridge.pos_to_int, (call arith.pos_succ, (var a))),
                                    (call core.int_succ, pa), (call pos_to_int_succ, (var a)));
                                let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pa)), (call core.int_double, (call core.int_succ, pa)),
                                    (expr succ_odd(builder, pa)));
                                let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_odd, pa),
                                    (call core.int_succ, dpa),
                                    (sym int_type, (call core.int_succ, dpa), (call core.int_odd, pa), (expr succ_double(builder, pa))));
                                (trans_chain int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_succ, (var a)))),
                                    [(call core.int_double, (call core.int_succ, pa)), e1],
                                    [(call core.int_succ, (call core.int_odd, pa)), e2],
                                    [(call core.int_succ, (call core.int_add, dpa, (decl core.int_one))), congruence_proof_3])
                            };
                            let y0 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (call ops.pos_x0, (var a)), (var b_))),
                                    (call core.int_succ,
                                        (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x0, (var a))), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let pab = (call core.int_add, pa, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_))), pab,
                                        (apply (fst (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_double, pab)), (call core.int_odd, pab),
                                        (expr succ_double(builder, pab)));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_double, pab),
                                        (call core.int_add, (call core.int_double, pa), (call core.int_double, pb)),
                                        (sym int_type, (call core.int_add, (call core.int_double, pa), (call core.int_double, pb)),
                                            (call core.int_double, pab), (expr add_dd(builder, pa, pb))));
                                    (trans_chain int_type, (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_)))),
                                        [(call core.int_odd, pab), e1],
                                        [(call core.int_succ, (call core.int_double, pab)), e2],
                                        [(call core.int_succ, (call core.int_add, (call core.int_double, pa), (call core.int_double, pb))), congruence_proof_3])
                                })
                            });
                            let yx1 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (call ops.pos_x0, (var a)), (var b_))),
                                    (call core.int_succ,
                                        (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x0, (var a))), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let pab = (call core.int_add, pa, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_))),
                                        (call core.int_succ, pab), (apply (snd (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pab)), (call core.int_double, (call core.int_succ, pab)),
                                        (expr succ_odd(builder, pab)));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_odd, pab),
                                        (call core.int_add, (call core.int_double, pa), (call core.int_odd, pb)),
                                        (sym int_type, (call core.int_add, (call core.int_double, pa), (call core.int_odd, pb)),
                                            (call core.int_odd, pab), (expr add_do(builder, pa, pb))));
                                    (trans_chain int_type,
                                        (call core.int_double, (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_)))),
                                        [(call core.int_double, (call core.int_succ, pab)), e1],
                                        [(call core.int_succ, (call core.int_odd, pab)), e2],
                                        [(call core.int_succ, (call core.int_add, (call core.int_double, pa), (call core.int_odd, pb))), congruence_proof_3])
                                })
                            });
                            (apply prec, my, y1, y0, yx1, (var y))
                        });
                        (pair p_add, p_car)
                    });
                    let cx1 = (lam [a: bin_pos_type, ih: (expr pair_prop(builder, kernel_term!(builder, (var a))))] {
                        let p_add = (lam [y: bin_pos_type] {
                            let my = (lam [y_: bin_pos_type] {
                                let xa = (call ops.pos_x1, (var a));
                                (id int_type, (call bridge.pos_to_int, (call arith.pos_add, xa, (var y_))),
                                    (call core.int_add, (call bridge.pos_to_int, xa), (call bridge.pos_to_int, (var y_))))
                            });
                            let y1 = {
                                let pa = (call bridge.pos_to_int, (var a));
                                let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                    (call bridge.pos_to_int, (call arith.pos_succ, (var a))),
                                    (call core.int_succ, pa), (call pos_to_int_succ, (var a)));
                                let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pa)), (call core.int_double, (call core.int_succ, pa)),
                                    (expr succ_odd(builder, pa)));
                                (trans int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_succ, (var a)))),
                                    (call core.int_double, (call core.int_succ, pa)),
                                    (call core.int_add, (call core.int_odd, pa), (decl core.int_one)), e1, e2)
                            };
                            let y0 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (call ops.pos_x1, (var a)), (var b_))),
                                    (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x1, (var a))), (call bridge.pos_to_int, (var b_))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_))),
                                        (call core.int_add, pa, pb), (apply (fst (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_add, (call core.int_odd, pa), (call core.int_double, pb)),
                                        (call core.int_odd, (call core.int_add, pa, pb)),
                                        (expr add_od(builder, pa, pb)));
                                    (trans int_type, (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_add, (var a), (var b_)))),
                                        (call core.int_odd, (call core.int_add, pa, pb)),
                                        (call core.int_add, (call core.int_odd, pa), (call core.int_double, pb)), e1,
                                        e2)
                                })
                            });
                            let yx1 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (call ops.pos_x1, (var a)), (var b_))),
                                    (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x1, (var a))), (call bridge.pos_to_int, (var b_))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let pab = (call core.int_add, pa, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_))),
                                        (call core.int_succ, pab), (apply (snd (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_add, (call core.int_odd, pa), (call core.int_odd, pb)),
                                        (call core.int_double, (call core.int_succ, pab)),
                                        (expr add_oo(builder, pa, pb)));
                                    (trans int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_)))),
                                        (call core.int_double, (call core.int_succ, pab)),
                                        (call core.int_add, (call core.int_odd, pa), (call core.int_odd, pb)), e1,
                                        e2)
                                })
                            });
                            (apply prec, my, y1, y0, yx1, (var y))
                        });
                        let p_car = (lam [y: bin_pos_type] {
                            let my = (lam [y_: bin_pos_type] {
                                let xa = (call ops.pos_x1, (var a));
                                (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, xa, (var y_))),
                                    (call core.int_succ, (call core.int_add, (call bridge.pos_to_int, xa), (call bridge.pos_to_int, (var y_)))))
                            });
                            let y1 = {
                                let pa = (call bridge.pos_to_int, (var a));
                                let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                    (call bridge.pos_to_int, (call arith.pos_succ, (var a))),
                                    (call core.int_succ, pa), (call pos_to_int_succ, (var a)));
                                let e2 = (sym int_type, (call core.int_succ, (call core.int_double, (call core.int_succ, pa))),
                                    (call core.int_odd, (call core.int_succ, pa)),
                                    (expr succ_double(builder, kernel_term!(builder, (call core.int_succ, pa)))));
                                let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))),
                                    (call core.int_double, (call core.int_succ, pa)),
                                    (call core.int_succ, (call core.int_odd, pa)),
                                    (sym int_type, (call core.int_succ, (call core.int_odd, pa)), (call core.int_double, (call core.int_succ, pa)),
                                        (expr succ_odd(builder, pa))));
                                (trans_chain int_type, (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_succ, (var a)))),
                                    [(call core.int_odd, (call core.int_succ, pa)), e1],
                                    [(call core.int_succ, (call core.int_double, (call core.int_succ, pa))), e2],
                                    [(call core.int_succ, (call core.int_add, (call core.int_odd, pa), (decl core.int_one))), congruence_proof_3])
                            };
                            let y0 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (call ops.pos_x1, (var a)), (var b_))),
                                    (call core.int_succ,
                                        (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x1, (var a))), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let pab = (call core.int_add, pa, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_))),
                                        (call core.int_succ, pab), (apply (snd (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_odd, pab)), (call core.int_double, (call core.int_succ, pab)),
                                        (expr succ_odd(builder, pab)));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))), (call core.int_odd, pab),
                                        (call core.int_add, (call core.int_odd, pa), (call core.int_double, pb)),
                                        (sym int_type, (call core.int_add, (call core.int_odd, pa), (call core.int_double, pb)),
                                            (call core.int_odd, pab), (expr add_od(builder, pa, pb))));
                                    (trans_chain int_type,
                                        (call core.int_double, (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_)))),
                                        [(call core.int_double, (call core.int_succ, pab)), e1],
                                        [(call core.int_succ, (call core.int_odd, pab)), e2],
                                        [(call core.int_succ, (call core.int_add, (call core.int_odd, pa), (call core.int_double, pb))), congruence_proof_3])
                                })
                            });
                            let yx1 = (lam [b_: bin_pos_type] {
                                let ih_y = (id int_type, (call bridge.pos_to_int, (call arith.pos_add_carry, (call ops.pos_x1, (var a)), (var b_))),
                                    (call core.int_succ,
                                        (call core.int_add, (call bridge.pos_to_int, (call ops.pos_x1, (var a))), (call bridge.pos_to_int, (var b_)))));
                                (lam [_ihy: ih_y] {
                                    let pa = (call bridge.pos_to_int, (var a));
                                    let pb = (call bridge.pos_to_int, (var b_));
                                    let pab = (call core.int_add, pa, pb);
                                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_odd, (var _w))),
                                        (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_))),
                                        (call core.int_succ, pab), (apply (snd (var ih)), (var b_)));
                                    let e2 = (sym int_type, (call core.int_succ, (call core.int_double, (call core.int_succ, pab))),
                                        (call core.int_odd, (call core.int_succ, pab)),
                                        (expr succ_double(builder, kernel_term!(builder, (call core.int_succ, pab)))));
                                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_succ, (var _w))),
                                        (call core.int_double, (call core.int_succ, pab)),
                                        (call core.int_add, (call core.int_odd, pa), (call core.int_odd, pb)),
                                        (sym int_type, (call core.int_add, (call core.int_odd, pa), (call core.int_odd, pb)),
                                            (call core.int_double, (call core.int_succ, pab)),
                                            (expr add_oo(builder, pa, pb))));
                                    (trans_chain int_type,
                                        (call core.int_odd, (call bridge.pos_to_int, (call arith.pos_add_carry, (var a), (var b_)))),
                                        [(call core.int_odd, (call core.int_succ, pab)), e1],
                                        [(call core.int_succ, (call core.int_double, (call core.int_succ, pab))), e2],
                                        [(call core.int_succ, (call core.int_add, (call core.int_odd, pa), (call core.int_odd, pb))), congruence_proof_3])
                                })
                            });
                            (apply prec, my, y1, y0, yx1, (var y))
                        });
                        (pair p_add, p_car)
                    });
                    (apply prec, mx, c1, c0, cx1, (var x))
                })
            }
        }?;

    let pos_to_int_add = define_term! { arena, declarations,
        let bin_pos_type = (decl ops.bin_pos);
        let int_type = (decl core.int);
        (pi [x: bin_pos_type, y: bin_pos_type]
            (id int_type, (call bridge.pos_to_int, (call arith.pos_add, (var x), (var y))),
                (call core.int_add, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y)))))
        := (lam [x: (decl ops.bin_pos)] (fst (call pos_to_int_add_pair, (var x))))
    }?;

    // 19. pos_to_int_mul : Π(x y : BinPos). pos_to_int (pos_mul x y) = pos_to_int x * pos_to_int y
    let pos_to_int_mul = define_theorem! { arena, declarations, |builder|
        let bin_pos_type = (decl ops.bin_pos);
        let int_type = (decl core.int);
        let prec = (decl_level ops.pos_rec, 0);
        [x: bin_pos_type, y: bin_pos_type]
        => (id int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var x), (var y))),
            (call core.int_mul, (call bridge.pos_to_int, (var x)), (call bridge.pos_to_int, (var y))))
        := {
            let mx = (lam [x_: bin_pos_type]
                (id int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var x_), (var y))),
                    (call core.int_mul, (call bridge.pos_to_int, (var x_)), (call bridge.pos_to_int, (var y)))));
            let c1 = {
                let py = (call bridge.pos_to_int, (var y));
                (sym int_type, (call core.int_mul, (decl core.int_one), py), py, (call mul_laws.int_mul_one_left, py))
            };
            let c0 = (lam [a: bin_pos_type] {
                let induction_hypothesis_type = (id int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var a), (var y))),
                    (call core.int_mul, (call bridge.pos_to_int, (var a)), (call bridge.pos_to_int, (var y))));
                (lam [ih: induction_hypothesis_type] {
                    let pa = (call bridge.pos_to_int, (var a));
                    let py = (call bridge.pos_to_int, (var y));
                    let e1 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_double, (var _w))),
                        (call bridge.pos_to_int, (call arith.pos_mul, (var a), (var y))),
                        (call core.int_mul, pa, py), (var ih));
                    let e2 = (sym int_type, (call core.int_mul, (call core.int_double, pa), py),
                        (call core.int_double, (call core.int_mul, pa, py)),
                        (call mul_laws.int_double_mul, pa, py));
                    (trans int_type, (call core.int_double, (call bridge.pos_to_int, (call arith.pos_mul, (var a), (var y)))),
                        (call core.int_double, (call core.int_mul, pa, py)),
                        (call core.int_mul, (call core.int_double, pa), py), e1, e2)
                })
            });
            let cx1 = (lam [a: bin_pos_type] {
                let induction_hypothesis_type = (id int_type, (call bridge.pos_to_int, (call arith.pos_mul, (var a), (var y))),
                    (call core.int_mul, (call bridge.pos_to_int, (var a)), (call bridge.pos_to_int, (var y))));
                (lam [ih: induction_hypothesis_type] {
                    let pa = (call bridge.pos_to_int, (var a));
                    let py = (call bridge.pos_to_int, (var y));
                    let dpa = (call core.int_double, pa);
                    let ay = (call arith.pos_mul, (var a), (var y));
                    let e2 = (cong int_type, int_type,
                        (lam [_w: int_type]
                            (call core.int_add, (call bridge.pos_to_int, (var y)), (call core.int_double, (var _w)))),
                        (call bridge.pos_to_int, ay), (call core.int_mul, pa, py), (var ih));
                    let congruence_proof_3 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_add, (call bridge.pos_to_int, (var y)), (var _w))),
                        (call core.int_double, (call core.int_mul, pa, py)), (call core.int_mul, dpa, py),
                        (sym int_type, (call core.int_mul, dpa, py), (call core.int_double, (call core.int_mul, pa, py)),
                            (call mul_laws.int_double_mul, pa, py)));
                    let symmetry_proof_5 = (sym int_type, (call core.int_mul, (call core.int_succ, dpa), py),
                        (call core.int_add, (call core.int_mul, dpa, py), py),
                        (call mul_laws.int_mul_succ_left, dpa, py));
                    let congruence_proof_6 = (cong int_type, int_type, (lam [_w: int_type] (call core.int_mul, (var _w), (call bridge.pos_to_int, (var y)))),
                        (call core.int_succ, dpa), (call core.int_odd, pa), (expr succ_double(builder, pa)));
                    (trans_chain int_type, (call bridge.pos_to_int, (call arith.pos_add, (var y), (call ops.pos_x0, ay))),
                        [(call core.int_add, py, (call core.int_double, (call bridge.pos_to_int, ay))), (call pos_to_int_add, (var y), (call ops.pos_x0, ay))],
                        [(call core.int_add, py, (call core.int_double, (call core.int_mul, pa, py))), e2],
                        [(call core.int_add, py, (call core.int_mul, dpa, py)), congruence_proof_3],
                        [(call core.int_add, (call core.int_mul, dpa, py), py), (call order_laws.int_add_comm, py, (call core.int_mul, dpa, py))],
                        [(call core.int_mul, (call core.int_succ, dpa), py), symmetry_proof_5],
                        [(call core.int_mul, (call core.int_odd, pa), py), congruence_proof_6])
                })
            });
            (apply prec, mx, c1, c0, cx1, (var x))
        }
    }?;

    // 20. pos_to_int_pos : Π(a : BinPos). int_lt int_zero (pos_to_int a)
    let pos_to_int_pos = define_term! { arena, declarations, |builder|
        let bin_pos_type = (decl ops.bin_pos);
        let int_type = (decl core.int);
        let prec = (decl_level ops.pos_rec, 0);
        (pi [a: (decl ops.bin_pos)] (call core.int_lt, (decl core.int_zero), (call bridge.pos_to_int, (var a))))
        := (lam [a: bin_pos_type] {
            let c0 = (lam [
                r: bin_pos_type,
                ih: (call core.int_lt, (decl core.int_zero), (call bridge.pos_to_int, (var r))),
            ] {
                let pr = (call bridge.pos_to_int, (var r));
                let zero_int = (decl core.int_zero);
                let multi_argument_application_1 = (call order_laws.int_add_monotone_both, (decl core.int_one), pr, zero_int, pr, (var ih),
                    (call order_laws.int_lt_to_le, zero_int, pr, (var ih)));
                let multi_argument_application_2 = (call order_laws.int_le_subst_left, (call core.int_add, (decl core.int_one), zero_int), (decl core.int_one),
                    (call core.int_add, pr, pr), (call order_laws.int_add_zero_right, (decl core.int_one)), multi_argument_application_1);
                (call order_laws.int_le_subst_right, (decl core.int_one), (call core.int_add, pr, pr),
                    (call core.int_double, pr),
                    (sym int_type, (call core.int_double, pr), (call core.int_add, pr, pr), (call order_laws.int_double_eq_add, pr)),
                    multi_argument_application_2)
            });
            let cx1 = (lam [
                r: bin_pos_type,
                ih: (call core.int_lt, (decl core.int_zero), (call bridge.pos_to_int, (var r))),
            ] {
                let pr = (call bridge.pos_to_int, (var r));
                let zero_int = (decl core.int_zero);
                let dpr = (call core.int_double, pr);
                let multi_argument_application_0 = (call order_laws.int_lt_to_le, zero_int, pr, (var ih));
                let d_nn = (call order_laws.int_le_subst_right, zero_int, (call core.int_add, pr, pr), dpr,
                    (sym int_type, dpr, (call core.int_add, pr, pr), (call order_laws.int_double_eq_add, pr)),
                    (call order_laws.int_add_monotone_both, zero_int, pr, zero_int, pr, multi_argument_application_0, multi_argument_application_0));
                let multi_argument_application_1 = (call order_laws.int_add_monotone_both, zero_int, dpr, (decl core.int_one), (decl core.int_one), d_nn,
                    (call order_laws.int_le_refl, (decl core.int_one)));
                (call order_laws.int_le_subst_right, (call core.int_add, zero_int, (decl core.int_one)),
                    (call core.int_add, dpr, (decl core.int_one)), (call core.int_odd, pr),
                    (expr succ_double(builder, pr)), multi_argument_application_1)
            });
            (apply prec,
                (lam [a_: bin_pos_type]
                    (call core.int_lt, (decl core.int_zero), (call bridge.pos_to_int, (var a_)))),
                (call order_laws.int_le_refl, (decl core.int_one)), c0, cx1, (var a))
        })
    }?;

    Some(PosHomomorphisms {
        pos_to_nat,
        pos_to_nat_eq_int,
        pos_to_int_add,
        pos_to_int_mul,
        pos_to_int_pos,
    })
}

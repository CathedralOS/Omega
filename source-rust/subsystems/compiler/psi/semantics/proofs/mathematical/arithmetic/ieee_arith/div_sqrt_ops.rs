// Emits checked IEEE-754 division and square-root operations plus their pure-binary witness evaluation lemmas.

use super::*;

/// Emit checked IEEE-754 division and square-root operations (`ieee_div`,
/// `ieee_sqrt`) and their witness evaluation lemmas (`ieee_div_fin_eq`,
/// `ieee_sqrt_fin_eq`) with zero kernel assumptions.
pub(in crate::arithmetic) fn emit_ieee_div_sqrt_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    bds: BinaryDivSqrtOps,
    ieee: IeeeOps,
    basic: IeeeBasicOps,
    ia: IeeeArithOps,
) -> Option<IeeeDivSqrtOps> {
    // 1. Helpers: div_shift, div_num, div_den, div_exp
    //    Given fmt and finite nonzero magnitudes mag1, mag2:
    //      sig1, exp1 = ieee_decode fmt mag1; sig2, exp2 = ieee_decode fmt mag2
    //      k = (p + 1) + max(0, bl(sig2) - bl(sig1))
    //      div_num = prepend_zeros (pos_to_count k) sig1
    //      div_den = sig2
    //      div_exp = (exp1 - exp2) - BPos k
    let div_shift = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let ft = (decl ia.fmt_ty);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let frec = (decl_level ia.fmt_rec, 0);
        let drec = (decl_level ia.dec_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl ia.fmt_ty), pos_type, pos_type, pos_type)
        := (lam [fmt: ft, mag1: pos_type, mag2: pos_type] {
            let base_k = (apply frec, (lam [_: ft] pos_type), (expr pos_lit(builder, bin, 25)), (expr pos_lit(builder, bin, 54)),
                (var fmt));
            let md = (lam [_: dec] pos_type);
            let lambda_term_1 = (lam [s1: pos_type, _e1: bi] {
                let br2 = (lam [s2: pos_type, _e2: bi] {
                    let bk = (shift base_k, 0, 4);
                    (apply brec, (lam [_: bi] pos_type), bk, (lam [d: pos_type] (call arith.pos_add, (shift bk, 0, 1), (var d))),
                        (lam [_: pos_type] (shift bk, 0, 1)),
                        (call arith.pos_sub_int, (call ia.pos_bit_len, (var s2)), (call ia.pos_bit_len, (var s1))))
                });
                (apply drec, md, br2, (call ia.ieee_decode, (var fmt), (var mag2)))
            });
            (apply drec, md, lambda_term_1, (call ia.ieee_decode, (var fmt), (var mag1)))
        })
    }?;

    let div_num = define_theorem! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let drec = (decl_level ia.dec_rec, 0);
        [fmt: (decl ia.fmt_ty), mag1: pos_type, mag2: pos_type]
        => pos_type
        := {
            let br = (lam [s1: pos_type, _e1: bi]
                (call basic.prepend_zeros, (call ia.pos_to_count, (call div_shift, (var fmt), (var mag1), (var mag2))),
                    (var s1)));
            (apply drec, (lam [_: dec] pos_type), br, (call ia.ieee_decode, (var fmt), (var mag1)))
        }
    }?;

    let div_den = define_theorem! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let drec = (decl_level ia.dec_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [mag2: pos_type] {
            let br = (lam [s2: pos_type, _e2: bi] (var s2));
            (apply drec, (lam [_: dec] pos_type), br, (call ia.ieee_decode, (var fmt), (var mag2)))
        })
    }?;

    let div_exp = define_theorem! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let drec = (decl_level ia.dec_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl bin.bin_pos), (decl bin.bin_pos), (decl bin.bin_int))
        := (lam [mag1: pos_type, mag2: pos_type] {
            let md = (lam [_: dec] bi);
            let lambda_term_1 = (lam [_s1: pos_type, e1: bi] {
                let br2 = (lam [_s2: pos_type, e2: bi]
                    (call arith.bin_sub, (call arith.bin_sub, (var e1), (var e2)),
                        (call bin.bin_pos_ctor, (call div_shift, (var fmt), (var mag1), (var mag2)))));
                (apply drec, md, br2, (call ia.ieee_decode, (var fmt), (var mag2)))
            });
            (apply drec, md, lambda_term_1, (call ia.ieee_decode, (var fmt), (var mag1)))
        })
    }?;

    // 2. Helpers: bin_is_odd, bin_half_even, sqrt_shift, sqrt_rad, sqrt_exp
    let pos_is_odd = define_term! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let two = (two);
        let prec = (decl_level bin.pos_rec, 0);
        (arrow (decl bin.bin_pos), (two))
        := (lam [x: pos_type]
            (apply prec, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                (lam [_: pos_type, _: two] (two_one)), (var x)))
    }?;

    let bin_is_odd = define_term! { arena, declarations,
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let two = (two);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl bin.bin_int), (two))
        := (lam [x: bi]
            (apply brec, (lam [_: bi] two), (two_zero), (lam [a: pos_type] (call pos_is_odd, (var a))),
                (lam [a: pos_type] (call pos_is_odd, (var a))), (var x)))
    }?;

    // bin_half : BinInt -> BinInt  (exact floor(x/2) for even x: PX0 r -> r!)
    let bin_half = define_term! { arena, declarations, |builder|
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let brec = (decl_level bin.bin_int_rec, 0);
        let prec = (decl_level bin.pos_rec, 0);
        (arrow (decl bin.bin_int), (decl bin.bin_int))
        := {
            let pos_half = (expr |builder: &Builder<'_>, ctor: u32, a: TermHandle| kernel_term!(builder, (apply prec, (lam [_: pos_type] bi), (decl bin.bin_zero), (lam [r: pos_type, _ih: bi] (call ctor, (var r))),
    (lam [r: pos_type, _ih: bi] (call ctor, (var r))), a)));
            (lam [x: bi]
                (apply brec, (lam [_: bi] bi), (decl bin.bin_zero),
                    (lam [a: pos_type]
                        (expr pos_half(builder, bin.bin_pos_ctor, kernel_term!(builder, (var a))))),
                    (lam [a: pos_type]
                        (expr pos_half(builder, bin.bin_neg_ctor, kernel_term!(builder, (var a))))),
                    (var x)))
        }
    }?;

    // sqrt_shift : IeeeFormat -> BinPos -> BinPos
    //   target_bl = 50 (Fmt32) or 108 (Fmt64); need = target_bl - bl(sig) >= 26
    //   adjust +1 if parity(need) != parity(exp) so `exp - s_shift` is ALWAYS even!
    let sqrt_shift = define_term! { arena, declarations, |builder|
        let ft = (decl ia.fmt_ty);
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let two = (two);
        let frec = (decl_level ia.fmt_rec, 0);
        let drec = (decl_level ia.dec_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl ia.fmt_ty), (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [fmt: ft, mag: pos_type] {
            let target_bl = (apply frec, (lam [_: ft] pos_type), (expr pos_lit(builder, bin, 50)), (expr pos_lit(builder, bin, 108)),
                (var fmt));
            let br = (lam [sig: pos_type, exp: bi] {
                let need = (apply brec, (lam [_: bi] pos_type), (decl bin.pos_one), (lam [r: pos_type] (var r)),
                    (lam [_: pos_type] (decl bin.pos_one)),
                    (call arith.pos_sub_int, (shift target_bl, 0, 2), (call ia.pos_bit_len, (var sig))));
                let adjust = (lam [nd: pos_type] {
                    let flip = (expr two_xor(
                                    builder,
                                    kernel_term!(builder, (call pos_is_odd, (var nd))),
                                    kernel_term!(builder, (call bin_is_odd, (var exp))),
                                ));
                    (case_two (lam [_: two] pos_type), (var nd), (call arith.pos_succ, (var nd)), flip)
                });
                (apply adjust, need)
            });
            (apply drec, (lam [_: dec] pos_type), br, (call ia.ieee_decode, (var fmt), (var mag)))
        })
    }?;

    let sqrt_rad = define_theorem! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let drec = (decl_level ia.dec_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [mag: pos_type] {
            let br = (lam [sig: pos_type, _exp: bi]
                (call basic.prepend_zeros, (call ia.pos_to_count, (call sqrt_shift, (var fmt), (var mag))), (var sig)));
            (apply drec, (lam [_: dec] pos_type), br, (call ia.ieee_decode, (var fmt), (var mag)))
        })
    }?;

    let sqrt_exp = define_theorem! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let dec = (decl ia.dec_ty);
        let drec = (decl_level ia.dec_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl bin.bin_pos), (decl bin.bin_int))
        := (lam [mag: pos_type] {
            let br = (lam [_sig: pos_type, exp: bi]
                (call bin_half,
                    (call arith.bin_sub, (var exp), (call bin.bin_pos_ctor, (call sqrt_shift, (var fmt), (var mag))))));
            (apply drec, (lam [_: dec] bi), br, (call ia.ieee_decode, (var fmt), (var mag)))
        })
    }?;

    // 3. ieee_div_from_qr : IeeeFormat -> IeeeRoundDir -> Two -> BinInt -> BinDivRem -> IeeeMeaning
    let ieee_div_from_qr = define_theorem! { arena, declarations,
        let dt = (decl ia.dir_ty);
        let two = (two);
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let bdr = (decl bds.bin_div_rem_ty);
        let meaning_type = (decl ieee.ieee_meaning);
        let drrec = (decl_level bds.bin_div_rem_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl ia.dir_ty), (two), (decl bin.bin_int), (decl bds.bin_div_rem_ty), (decl ieee.ieee_meaning))
        := (lam [dir: dt, neg: two, exp_q: bi, dr: bdr] {
            let br = (lam [qb: bi, rb: bi] {
                let r_nz = (apply brec, (lam [_: bi] two), (two_zero), (lam [_: pos_type] (two_one)), (lam [_: pos_type] (two_one)),
                    (var rb));
                let bp = (lam [q: pos_type]
                    (call ia.ieee_round_dyadic, (var fmt), (var dir), (var neg), (var q), (var exp_q), (shift r_nz, 0, 1)));
                (apply brec, (lam [_: bi] meaning_type), (decl ieee.ieee_nan), bp, (lam [_: pos_type] (decl ieee.ieee_nan)),
                    (var qb))
            });
            (apply drrec, (lam [_: bdr] meaning_type), br, (var dr))
        })
    }?;

    // 4. ieee_div : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_div = define_term! { arena, declarations, |builder|
            let meaning_type = (decl ieee.ieee_meaning);
            let dt = (decl ia.dir_ty);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let two = (two);
            let irec = (decl_level ieee.ieee_meaning_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            (arrow (decl ia.fmt_ty), (decl ia.dir_ty), meaning_type, meaning_type, meaning_type)
            := {
                let signed_inf = (expr |builder: &Builder<'_>, neg: TermHandle| kernel_term!(builder, (case_two (lam [_: two] meaning_type), (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), neg)));
                let signed_zero = (expr |builder: &Builder<'_>, neg: TermHandle| kernel_term!(builder, (case_two (lam [_: two] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)), (decl ieee.ieee_neg_zero),
        neg)));
                let div_mag = (expr |builder: &Builder<'_>, neg: TermHandle, mag1: TermHandle, mag2: TermHandle| kernel_term!(builder, (call ieee_div_from_qr, (var fmt), (var dir), neg, (call div_exp, (var fmt), mag1, mag2),
        (call bds.pos_div_rem, (call div_num, (var fmt), mag1, mag2), (call div_den, (var fmt), mag2)))));
                (lam [fmt: (decl ia.fmt_ty), dir: dt, a: meaning_type, b_: meaning_type] {
                    let mi = (lam [_: meaning_type] meaning_type);
                    let a_inf = (expr |builder: &Builder<'_>, na: TermHandle| kernel_term!(builder, {
        let r_fin = (lam [qb: bi] {
            let na1 = (shift na, 0, 1);
            (apply brec, (lam [_: bi] meaning_type), (expr signed_inf(builder, na1)),
                (lam [_: pos_type] (expr signed_inf(builder, kernel_term!(builder, (shift na1, 0, 1))))),
                (lam [_: pos_type]
                    (expr signed_inf(builder, two_not(builder, kernel_term!(builder, (shift na1, 0, 1)))))),
                (var qb))
        });
        (apply irec, mi, (decl ieee.ieee_nan), (decl ieee.ieee_nan), (decl ieee.ieee_nan),
            (expr signed_inf(builder, two_not(builder, na))), r_fin, (var b_))
    }));
                    let a_zero = (expr |builder: &Builder<'_>, na: TermHandle| kernel_term!(builder, {
        let r_fin = (lam [qb: bi] {
            let na1 = (shift na, 0, 1);
            (apply brec, (lam [_: bi] meaning_type), (decl ieee.ieee_nan),
                (lam [_: pos_type] (expr signed_zero(builder, kernel_term!(builder, (shift na1, 0, 1))))),
                (lam [_: pos_type]
                    (expr signed_zero(builder, two_not(builder, kernel_term!(builder, (shift na1, 0, 1)))))),
                (var qb))
        });
        (apply irec, mi, (decl ieee.ieee_nan), (expr signed_zero(builder, two_not(builder, na))),
            (expr signed_zero(builder, na)), (decl ieee.ieee_nan), r_fin, (var b_))
    }));
                    let a_nz = (expr |builder: &Builder<'_>, na: TermHandle| kernel_term!(builder, (lam [mag1: pos_type] {
        let na1 = (shift na, 0, 1);
        let r_fin = (lam [qb: bi] {
            let na2 = (shift na1, 0, 1);
            (apply brec, (lam [_: bi] meaning_type), (expr signed_inf(builder, na2)),
                (lam [mag2: pos_type]
                    (expr div_mag(
                                                            builder,
                                                            kernel_term!(builder, (shift na2, 0, 1)),
                                                            kernel_term!(builder, (var mag1)),
                                                            kernel_term!(builder, (var mag2)),
                                                        ))),
                (lam [mag2: pos_type]
                    (expr div_mag(
                                                            builder,
                                                            two_not(builder, kernel_term!(builder, (shift na2, 0, 1))),
                                                            kernel_term!(builder, (var mag1)),
                                                            kernel_term!(builder, (var mag2)),
                                                        ))),
                (var qb))
        });
        (apply irec, mi, (decl ieee.ieee_nan), (expr signed_zero(builder, two_not(builder, na1))),
            (expr signed_zero(builder, na1)), (expr signed_inf(builder, two_not(builder, na1))), r_fin, (var b_))
    })));
                    let a_fin = (lam [qa: bi]
                        (apply brec, (lam [_: bi] meaning_type), (expr a_zero(builder, kernel_term!(builder, (two_zero)))),
                            (expr a_nz(builder, kernel_term!(builder, (two_zero)))),
                            (expr a_nz(builder, kernel_term!(builder, (two_one)))), (var qa)));
                    (apply irec, mi, (decl ieee.ieee_nan), (expr a_inf(builder, kernel_term!(builder, (two_one)))),
                        (expr a_inf(builder, kernel_term!(builder, (two_zero)))),
                        (expr a_zero(builder, kernel_term!(builder, (two_one)))), a_fin, (var a))
                })
            }
        }?;

    // 5. ieee_div_fin_eq : pure-binary witness evaluation lemma for finite nonzero division!
    //    LHS is literally `ieee_div fmt dir (ieee_finite q1) (ieee_finite q2)` (zero unfolding on concrete inputs!).
    let bin_abs = define_term! { arena, declarations,
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl bin.bin_int), (decl bin.bin_int))
        := (lam [x: bi]
            (apply brec, (lam [_: bi] bi), (decl bin.bin_zero), (lam [a: pos_type] (call bin.bin_pos_ctor, (var a))),
                (lam [a: pos_type] (call bin.bin_pos_ctor, (var a))), (var x)))
    }?;

    let bin_is_neg = define_term! { arena, declarations,
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let two = (two);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl bin.bin_int), (two))
        := (lam [x: bi]
            (apply brec, (lam [_: bi] two), (two_zero), (lam [_: pos_type] (two_zero)), (lam [_: pos_type] (two_one)),
                (var x)))
    }?;

    // Helper: BPos a = BPos b -> a = b; BZero = BPos a -> goal
    let bin_pos_inj = define_term! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let brec = (decl_level bin.bin_int_rec, 0);
        (pi [a: pos_type, b_: pos_type]
            (arrow (id bi, (call bin.bin_pos_ctor, (var a)), (call bin.bin_pos_ctor, (var b_))),
                (id pos_type, (var a), (var b_))))
        := {
            let proj = (lam [z: bi]
                (apply brec, (lam [_: bi] pos_type), (decl bin.pos_one), (lam [x: pos_type] (var x)),
                    (lam [x: pos_type] (var x)), (var z)));
            (lam [
                a: pos_type,
                b_: pos_type,
                h: (id bi, (call bin.bin_pos_ctor, (var a)), (call bin.bin_pos_ctor, (var b_))),
            ]
                (cong bi, pos_type, proj, (call bin.bin_pos_ctor, (var a)), (call bin.bin_pos_ctor, (var b_)), (var h)))
        }
    }?;

    let ieee_div_fin_eq = define_term! { arena, declarations, |builder|
            {
                let ft = (decl ia.fmt_ty);
                let dt = (decl ia.dir_ty);
                let bi = (decl bin.bin_int);
                let pos_type = (decl bin.bin_pos);
                let two = (two);
                let meaning_type = (decl ieee.ieee_meaning);
                let parameters = (expr [
                    ("fmt", ft),
                    ("dir", dt),
                    ("q1", bi),
                    ("q2", bi),
                    ("mag1", pos_type),
                    ("mag2", pos_type),
                    ("num", pos_type),
                    ("sig2", pos_type),
                    ("q", pos_type),
                    ("r", bi),
                    ("exp_q", bi),
                    ("neg", two),
                ]);
                (expr bind_pis(builder, &parameters, |builder| {
                    let fmt = kernel_term!(builder, (var fmt));
                    let dir = kernel_term!(builder, (var dir));
                    let q1 = kernel_term!(builder, (var q1));
                    let q2 = kernel_term!(builder, (var q2));
                    let mag1 = kernel_term!(builder, (var mag1));
                    let mag2 = kernel_term!(builder, (var mag2));
                    let num = kernel_term!(builder, (var num));
                    let divisor_significand = kernel_term!(builder, (var sig2));
                    let quotient_term = kernel_term!(builder, (var q));
                    let remainder_term = kernel_term!(builder, (var r));
                    let exp_q = kernel_term!(builder, (var exp_q));
                    let neg = kernel_term!(builder, (var neg));
                    let goal = kernel_term!(builder, (id meaning_type, (call ieee_div, fmt, dir, (call ieee.ieee_finite, q1), (call ieee.ieee_finite, q2)),
        (call ieee_div_from_qr, fmt, dir, neg, exp_q,
            (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, quotient_term), remainder_term))));
                    let h1 = kernel_term!(builder, (id bi, (call bin_abs, q1), (call bin.bin_pos_ctor, mag1)));
                    let h2 = kernel_term!(builder, (id bi, (call bin_abs, q2), (call bin.bin_pos_ctor, mag2)));
                    let h3 = kernel_term!(builder, (id two,
        (expr two_xor(
                            builder,
                            kernel_term!(builder, (call bin_is_neg, q1)),
                            kernel_term!(builder, (call bin_is_neg, q2)),
                        )),
        neg));
                    let equality_type_4 = kernel_term!(builder, (id pos_type, (call div_num, fmt, mag1, mag2), num));
                    let equality_type_5 = kernel_term!(builder, (id pos_type, (call div_den, fmt, mag2), divisor_significand));
                    let equality_type_6 = kernel_term!(builder, (id bi, (call div_exp, fmt, mag1, mag2), exp_q));
                    let equality_type_7 = kernel_term!(builder, (id bi, (call arith.bin_add, (call bin.bin_pos_ctor, (call arith.pos_mul, quotient_term, divisor_significand)), remainder_term),
        (call bin.bin_pos_ctor, num)));
                    let equality_type_8 = kernel_term!(builder, (id two, (call bin.bin_le, (decl bin.bin_zero), remainder_term), (two_one)));
                    let equality_type_9 = kernel_term!(builder, (id two, (call bin.bin_lt, remainder_term, (call bin.bin_pos_ctor, divisor_significand)), (two_one)));
                    fold_arrows(builder, &[h1, h2, h3, equality_type_4, equality_type_5, equality_type_6, equality_type_7, equality_type_8, equality_type_9], goal)
                }))
            }
            := {
                let ft = (decl ia.fmt_ty);
                let dt = (decl ia.dir_ty);
                let bi = (decl bin.bin_int);
                let pos_type = (decl bin.bin_pos);
                let two = (two);
                let bdr = (decl bds.bin_div_rem_ty);
                let meaning_type = (decl ieee.ieee_meaning);
                let brec = (decl_level bin.bin_int_rec, 0);
                let disc_z_pos = (expr |builder: &Builder<'_>,
                                  x: TermHandle,
                                  eq: TermHandle,
                                  goal: TermHandle| kernel_term!(builder, {
        let mot = (lam [_z: bi, _p: (id bi, (decl bin.bin_zero), (var _z))] {
            let shifted_term_2 = (shift goal, 0, 2);
            (apply (decl_level bin.bin_int_rec, 1), (lam [_: bi] (type_sort 0)), (id two, (two_zero), (two_zero)),
                (lam [_: pos_type] (shift shifted_term_2, 0, 1)), (lam [_: pos_type] (shift shifted_term_2, 0, 1)), (var _z))
        });
        (id_eliminate mot, (refl two, (two_zero)), (call bin.bin_pos_ctor, x), eq)
    }));
                let prove_core = (expr |builder: &Builder<'_>,
                                  a1: TermHandle,
                                  a2: TermHandle,
                                  neg_val: TermHandle,
                                  h1: TermHandle,
                                  h2: TermHandle,
                                  h3: TermHandle| kernel_term!(builder, {
        let fmt = (var fmt);
        let dir = (var dir);
        let mag1 = (var mag1);
        let mag2 = (var mag2);
        let neg = (var neg);
        let raw_t = (expr |builder: &Builder<'_>, ng: TermHandle, m1: TermHandle, m2: TermHandle| kernel_term!(builder, (call ieee_div_from_qr, fmt, dir, ng, (call div_exp, fmt, m1, m2),
        (call bds.pos_div_rem, (call div_num, fmt, m1, m2), (call div_den, fmt, m2)))));
        let s1 = (cong pos_type, meaning_type,
            (lam [_w: pos_type] {
                let a2_1 = (shift a2, 0, 1);
                (call ieee_div_from_qr, (var fmt), (var dir), (shift neg_val, 0, 1), (call div_exp, (var fmt), (var _w), a2_1),
                    (call bds.pos_div_rem, (call div_num, (var fmt), (var _w), a2_1), (call div_den, (var fmt), a2_1)))
            }),
            a1, mag1, (call bin_pos_inj, a1, mag1, h1));
        let s2 = (cong pos_type, meaning_type,
            (lam [_w: pos_type]
                (call ieee_div_from_qr, (var fmt), (var dir), (shift neg_val, 0, 1),
                    (call div_exp, (var fmt), (var mag1), (var _w)),
                    (call bds.pos_div_rem, (call div_num, (var fmt), (var mag1), (var _w)), (call div_den, (var fmt), (var _w))))),
            a2, mag2, (call bin_pos_inj, a2, mag2, h2));
        let s3 = (cong two, meaning_type,
            (lam [_w: two]
                (call ieee_div_from_qr, (var fmt), (var dir), (var _w), (call div_exp, (var fmt), (var mag1), (var mag2)),
                    (call bds.pos_div_rem, (call div_num, (var fmt), (var mag1), (var mag2)), (call div_den, (var fmt), (var mag2))))),
            neg_val, neg, h3);
        let dn = (call div_num, fmt, mag1, mag2);
        let dd = (call div_den, fmt, mag2);
        let congruence_proof_4 = (cong bi, meaning_type,
            (lam [_w: bi]
                (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var _w),
                    (call bds.pos_div_rem, (shift dn, 0, 1), (shift dd, 0, 1)))),
            (call div_exp, fmt, mag1, mag2), (var exp_q), (var h6));
        let congruence_proof_5 = (cong pos_type, meaning_type,
            (lam [_w: pos_type]
                (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var exp_q),
                    (call bds.pos_div_rem, (var _w), (shift dd, 0, 1)))),
            dn, (var num), (var h4));
        let congruence_proof_6 = (cong pos_type, meaning_type,
            (lam [_w: pos_type]
                (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var exp_q),
                    (call bds.pos_div_rem, (var num), (var _w)))),
            dd, (var sig2), (var h5));
        let congruence_proof_7 = (cong bdr, meaning_type,
            (lam [_w: bdr] (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var exp_q), (var _w))),
            (call bds.pos_div_rem, (var num), (var sig2)),
            (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, (var q)), (var r)),
            (call bds.pos_div_rem_unique, (var num), (var sig2), (var q), (var r), (var h7), (var h8), (var h9)));
        (trans_chain meaning_type, (expr raw_t(builder, neg_val, a1, a2)),
            [(expr raw_t(builder, neg_val, mag1, a2)), s1], [(expr raw_t(builder, neg_val, mag1, mag2)), s2],
            [(expr raw_t(builder, neg, mag1, mag2)), s3],
            [(call ieee_div_from_qr, fmt, dir, neg, (var exp_q), (call bds.pos_div_rem, dn, dd)), congruence_proof_4],
            [(call ieee_div_from_qr, fmt, dir, neg, (var exp_q), (call bds.pos_div_rem, (var num), dd)), congruence_proof_5],
            [(call ieee_div_from_qr, fmt, dir, neg, (var exp_q), (call bds.pos_div_rem, (var num), (var sig2))), congruence_proof_6],
            [(call ieee_div_from_qr, fmt, dir, neg, (var exp_q),
                    (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, (var q)), (var r))), congruence_proof_7])
    }));
                let body_for = (expr |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| kernel_term!(builder, {
        let goal = (id meaning_type,
            (call ieee_div, (var fmt), (var dir), (call ieee.ieee_finite, q1), (call ieee.ieee_finite, q2)),
            (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var exp_q),
                (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, (var q)), (var r))));
        let h1 = (id bi, (call bin_abs, q1), (call bin.bin_pos_ctor, (var mag1)));
        let h2 = (id bi, (call bin_abs, q2), (call bin.bin_pos_ctor, (var mag2)));
        let h3 = (id two,
            (expr two_xor(
                            builder,
                            kernel_term!(builder, (call bin_is_neg, q1)),
                            kernel_term!(builder, (call bin_is_neg, q2)),
                        )),
            (var neg));
        let equality_type_4 = (id pos_type, (call div_num, (var fmt), (var mag1), (var mag2)), (var num));
        let equality_type_5 = (id pos_type, (call div_den, (var fmt), (var mag2)), (var sig2));
        let equality_type_6 = (id bi, (call div_exp, (var fmt), (var mag1), (var mag2)), (var exp_q));
        let equality_type_7 = (id bi, (call arith.bin_add, (call bin.bin_pos_ctor, (call arith.pos_mul, (var q), (var sig2))), (var r)),
            (call bin.bin_pos_ctor, (var num)));
        let equality_type_8 = (id two, (call bin.bin_le, (decl bin.bin_zero), (var r)), (two_one));
        let equality_type_9 = (id two, (call bin.bin_lt, (var r), (call bin.bin_pos_ctor, (var sig2))), (two_one));
        (expr fold_arrows(builder, &[h1, h2, h3, equality_type_4, equality_type_5, equality_type_6, equality_type_7, equality_type_8, equality_type_9], goal))
    }));
                let build_hyps = (expr |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| kernel_term!(builder, {
        let fmt = (var fmt);
        let mag1 = (var mag1);
        let mag2 = (var mag2);
        let num = (var num);
        let divisor_significand = (var sig2);
        let quotient_term = (var q);
        let remainder_term = (var r);
        let exp_q = (var exp_q);
        let neg = (var neg);
        (expr [
                        (
                            "h1",
                            kernel_term!(builder, (id bi, (call bin_abs, q1), (call bin.bin_pos_ctor, mag1))),
                        ),
                        (
                            "h2",
                            kernel_term!(builder, (id bi, (call bin_abs, q2), (call bin.bin_pos_ctor, mag2))),
                        ),
                        (
                            "h3",
                            kernel_term!(builder, (id two,
        (expr two_xor(
                                    builder,
                                    kernel_term!(builder, (call bin_is_neg, q1)),
                                    kernel_term!(builder, (call bin_is_neg, q2)),
                                )),
        neg)),
                        ),
                        (
                            "h4",
                            kernel_term!(builder, (id pos_type, (call div_num, fmt, mag1, mag2), num)),
                        ),
                        (
                            "h5",
                            kernel_term!(builder, (id pos_type, (call div_den, fmt, mag2), divisor_significand)),
                        ),
                        (
                            "h6",
                            kernel_term!(builder, (id bi, (call div_exp, fmt, mag1, mag2), exp_q)),
                        ),
                        (
                            "h7",
                            kernel_term!(builder, (id bi, (call arith.bin_add, (call bin.bin_pos_ctor, (call arith.pos_mul, quotient_term, divisor_significand)), remainder_term),
        (call bin.bin_pos_ctor, num))),
                        ),
                        (
                            "h8",
                            kernel_term!(builder, (id two, (call bin.bin_le, (decl bin.bin_zero), remainder_term), (two_one))),
                        ),
                        (
                            "h9",
                            kernel_term!(builder, (id two, (call bin.bin_lt, remainder_term, (call bin.bin_pos_ctor, divisor_significand)), (two_one))),
                        ),
                    ])
    }));
                let goal_for = (expr |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| kernel_term!(builder, (id meaning_type,
        (call ieee_div, (var fmt), (var dir), (call ieee.ieee_finite, q1), (call ieee.ieee_finite, q2)),
        (call ieee_div_from_qr, (var fmt), (var dir), (var neg), (var exp_q),
            (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, (var q)), (var r))))));
                let parameters = (expr [
                    ("fmt", ft),
                    ("dir", dt),
                    ("q1", bi),
                    ("q2", bi),
                    ("mag1", pos_type),
                    ("mag2", pos_type),
                    ("num", pos_type),
                    ("sig2", pos_type),
                    ("q", pos_type),
                    ("r", bi),
                    ("exp_q", bi),
                    ("neg", two),
                ]);
                (expr bind_lams(builder, &parameters, |builder| {
                    let m1 = kernel_term!(builder, (lam [q1_: bi] (expr body_for(builder, kernel_term!(builder, (var q1_)), kernel_term!(builder, (var q2))))));
                    let q1_z_hyps = build_hyps(builder, kernel_term!(builder, (decl bin.bin_zero)), kernel_term!(builder, (var q2)));
                    let q1_z = bind_lams_shifted(builder, &q1_z_hyps, 0, |builder| {
                        let goal = goal_for(builder, kernel_term!(builder, (decl bin.bin_zero)), kernel_term!(builder, (var q2)));
                        disc_z_pos(builder, kernel_term!(builder, (var mag1)), kernel_term!(builder, (var h1)), goal)
                    });
                    let q1_nz = |builder: &Builder<'_>, q1_neg: bool| {
                        let ctor1 = if q1_neg {
                            bin.bin_neg_ctor
                        } else {
                            bin.bin_pos_ctor
                        };
                        kernel_term!(builder, (lam [a1: pos_type] {
        let m2 = (lam [q2_: bi]
            (expr body_for(
                                    builder,
                                    kernel_term!(builder, (call ctor1, (var a1))),
                                    kernel_term!(builder, (var q2_)),
                                )));
        let q2_z_hyps = (expr build_hyps(
                                builder,
                                kernel_term!(builder, (call ctor1, (var a1))),
                                kernel_term!(builder, (decl bin.bin_zero)),
                            ));
        let q2_z = (expr bind_lams_shifted(builder, &q2_z_hyps, 0, |builder| {
                                let goal = goal_for(
                                    builder,
                                    kernel_term!(builder, (call ctor1, (var a1))),
                                    kernel_term!(builder, (decl bin.bin_zero)),
                                );
                                disc_z_pos(builder, kernel_term!(builder, (var mag2)), kernel_term!(builder, (var h2)), goal)
                            }));
        let q2_nz = (expr |builder: &Builder<'_>, q2_neg: bool| kernel_term!(builder, {
        let ctor2 = (expr if q2_neg {
                                    bin.bin_neg_ctor
                                } else {
                                    bin.bin_pos_ctor
                                });
        (lam [a2: pos_type] {
            let neg_lit = (expr if q1_neg != q2_neg {
                                        kernel_term!(builder, (two_one))
                                    } else {
                                        kernel_term!(builder, (two_zero))
                                    });
            let nz_hyps = (expr build_hyps(
                                        builder,
                                        kernel_term!(builder, (call ctor1, (var a1))),
                                        kernel_term!(builder, (call ctor2, (var a2))),
                                    ));
            (expr bind_lams_shifted(builder, &nz_hyps, 0, |builder| {
                                        prove_core(
                                            builder,
                                            kernel_term!(builder, (var a1)),
                                            kernel_term!(builder, (var a2)),
                                            neg_lit,
                                            kernel_term!(builder, (var h1)),
                                            kernel_term!(builder, (var h2)),
                                            kernel_term!(builder, (var h3)),
                                        )
                                    }))
        })
    }));
        (apply brec, m2, q2_z, (expr q2_nz(builder, false)), (expr q2_nz(builder, true)), (var q2))
    }))
                    };
                    kernel_term!(builder, (apply brec, m1, q1_z, (expr q1_nz(builder, false)), (expr q1_nz(builder, true)), (var q1)))
                }))
            }
        }?;

    // 6. ieee_sqrt : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning
    let ieee_sqrt = define_theorem! { arena, declarations,
        let dt = (decl ia.dir_ty);
        let meaning_type = (decl ieee.ieee_meaning);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let irec = (decl_level ieee.ieee_meaning_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        [fmt: (decl ia.fmt_ty)]
        => (arrow (decl ia.dir_ty), (decl ieee.ieee_meaning), (decl ieee.ieee_meaning))
        := (lam [dir: dt, a: meaning_type] {
            let c_fin = (lam [qa: bi]
                (apply brec, (lam [_: bi] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)),
                    (lam [mag: pos_type]
                        (call ieee_div_from_qr, (var fmt), (var dir), (two_zero), (call sqrt_exp, (var fmt), (var mag)),
                            (call bds.pos_isqrt_rem, (call sqrt_rad, (var fmt), (var mag))))),
                    (lam [_: pos_type] (decl ieee.ieee_nan)), (var qa)));
            (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan), (decl ieee.ieee_nan),
                (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_zero), c_fin, (var a))
        })
    }?;

    // 7. ieee_sqrt_fin_eq : pure-binary witness evaluation lemma for positive finite sqrt!
    //    LHS is literally `ieee_sqrt fmt dir (ieee_finite (BPos mag))`!
    let ieee_sqrt_fin_eq = define_term! { arena, declarations, |builder|
        {
            let ft = (decl ia.fmt_ty);
            let dt = (decl ia.dir_ty);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let two = (two);
            let meaning_type = (decl ieee.ieee_meaning);
            let parameters = (expr [
                ("fmt", ft),
                ("dir", dt),
                ("mag", pos_type),
                ("rad", pos_type),
                ("s", pos_type),
                ("r", bi),
                ("half_exp", bi),
            ]);
            (expr bind_pis(builder, &parameters, |builder| {
                let fmt = kernel_term!(builder, (var fmt));
                let dir = kernel_term!(builder, (var dir));
                let mag = kernel_term!(builder, (var mag));
                let rad = kernel_term!(builder, (var rad));
                let root_term = kernel_term!(builder, (var s));
                let remainder_term = kernel_term!(builder, (var r));
                let half_exp = kernel_term!(builder, (var half_exp));
                let goal = kernel_term!(builder, (id meaning_type, (call ieee_sqrt, fmt, dir, (call ieee.ieee_finite, (call bin.bin_pos_ctor, mag))),
    (call ieee_div_from_qr, fmt, dir, (two_zero), half_exp,
        (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, root_term), remainder_term))));
                let h1 = kernel_term!(builder, (id pos_type, (call sqrt_rad, fmt, mag), rad));
                let h2 = kernel_term!(builder, (id bi, (call sqrt_exp, fmt, mag), half_exp));
                let h3 = kernel_term!(builder, (id bi,
    (call arith.bin_add, (call bin.bin_pos_ctor, (call arith.pos_mul, root_term, root_term)), remainder_term),
    (call bin.bin_pos_ctor, rad)));
                let equality_type_4 = kernel_term!(builder, (id two, (call bin.bin_le, (decl bin.bin_zero), remainder_term), (two_one)));
                let equality_type_5 = kernel_term!(builder, (id two, (call bin.bin_le, remainder_term, (call bin.bin_pos_ctor, (call bin.pos_x0, root_term))), (two_one)));
                fold_arrows(builder, &[h1, h2, h3, equality_type_4, equality_type_5], goal)
            }))
        }
        := {
            let ft = (decl ia.fmt_ty);
            let dt = (decl ia.dir_ty);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let two = (two);
            let bdr = (decl bds.bin_div_rem_ty);
            let meaning_type = (decl ieee.ieee_meaning);
            let parameters = (expr [
                ("fmt", ft),
                ("dir", dt),
                ("mag", pos_type),
                ("rad", pos_type),
                ("s", pos_type),
                ("r", bi),
                ("half_exp", bi),
            ]);
            (expr bind_lams(builder, &parameters, |builder| {
                let fmt = kernel_term!(builder, (var fmt));
                let mag = kernel_term!(builder, (var mag));
                let rad = kernel_term!(builder, (var rad));
                let root_term = kernel_term!(builder, (var s));
                let remainder_term = kernel_term!(builder, (var r));
                let half_exp = kernel_term!(builder, (var half_exp));
                let hyps = [
                    (
                        "h1",
                        kernel_term!(builder, (id pos_type, (call sqrt_rad, fmt, mag), rad)),
                    ),
                    (
                        "h2",
                        kernel_term!(builder, (id bi, (call sqrt_exp, fmt, mag), half_exp)),
                    ),
                    (
                        "h3",
                        kernel_term!(builder, (id bi,
    (call arith.bin_add, (call bin.bin_pos_ctor, (call arith.pos_mul, root_term, root_term)), remainder_term),
    (call bin.bin_pos_ctor, rad))),
                    ),
                    (
                        "h4",
                        kernel_term!(builder, (id two, (call bin.bin_le, (decl bin.bin_zero), remainder_term), (two_one))),
                    ),
                    (
                        "h5",
                        kernel_term!(builder, (id two, (call bin.bin_le, remainder_term, (call bin.bin_pos_ctor, (call bin.pos_x0, root_term))), (two_one))),
                    ),
                ];
                bind_lams_shifted(builder, &hyps, 0, |builder| {
                    let fmt = kernel_term!(builder, (var fmt));
                    let dir = kernel_term!(builder, (var dir));
                    let mag = kernel_term!(builder, (var mag));
                    let rad = kernel_term!(builder, (var rad));
                    let root_term = kernel_term!(builder, (var s));
                    let remainder_term = kernel_term!(builder, (var r));
                    let half_exp = kernel_term!(builder, (var half_exp));
                    let sr = kernel_term!(builder, (call sqrt_rad, fmt, mag));
                    let se = kernel_term!(builder, (call sqrt_exp, fmt, mag));
                    let p1 = kernel_term!(builder, (cong bi, meaning_type,
    (lam [_w: bi]
        (call ieee_div_from_qr, (var fmt), (var dir), (two_zero), (var _w), (call bds.pos_isqrt_rem, (shift sr, 0, 1)))),
    se, half_exp, (var h2)));
                    let p2 = kernel_term!(builder, (cong pos_type, meaning_type,
    (lam [_w: pos_type]
        (call ieee_div_from_qr, (var fmt), (var dir), (two_zero), (var half_exp), (call bds.pos_isqrt_rem, (var _w)))),
    sr, rad, (var h1)));
                    let uniq = kernel_term!(builder, (call bds.pos_isqrt_rem_unique, rad, root_term, remainder_term, (var h3), (var h4), (var h5)));
                    let p3 = kernel_term!(builder, (cong bdr, meaning_type,
    (lam [_w: bdr] (call ieee_div_from_qr, (var fmt), (var dir), (two_zero), (var half_exp), (var _w))),
    (call bds.pos_isqrt_rem, rad), (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, root_term), remainder_term),
    uniq));
                    kernel_term!(builder, (trans_chain meaning_type, (call ieee_div_from_qr, fmt, dir, (two_zero), se, (call bds.pos_isqrt_rem, sr)),
    [(call ieee_div_from_qr, fmt, dir, (two_zero), half_exp, (call bds.pos_isqrt_rem, sr)), p1],
    [(call ieee_div_from_qr, fmt, dir, (two_zero), half_exp, (call bds.pos_isqrt_rem, rad)), p2],
    [(call ieee_div_from_qr, fmt, dir, (two_zero), half_exp,
            (call bds.bin_div_rem_mk, (call bin.bin_pos_ctor, root_term), remainder_term)), p3]))
                })
            }))
        }
    }?;

    Some(IeeeDivSqrtOps {
        div_num,
        div_den,
        div_exp,
        sqrt_rad,
        sqrt_exp,
        ieee_div_from_qr,
        ieee_div,
        ieee_div_fin_eq,
        ieee_sqrt,
        ieee_sqrt_fin_eq,
    })
}

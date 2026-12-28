// Emits checked IEEE-754 binary32/binary64 rounding, add, sub, mul, fma, and integer conversion definitions.

use super::*;

/// Emit checked bit-exact IEEE-754 binary32/binary64 arithmetic operations
/// (`ieee_round_dyadic`, `ieee_add`, `ieee_sub`, `ieee_mul`, `ieee_fma`,
/// `ieee_from_bin_int`) across all four IEEE-754 rounding directions.
pub(in crate::arithmetic) fn emit_ieee_arith_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    ieee: IeeeOps,
    basic: IeeeBasicOps,
) -> Option<IeeeArithOps> {
    let pos_t = arena.insert(Term::Constant {
        declaration: bin.bin_pos,
        levels: Vec::new(),
    });
    let bi_t = arena.insert(Term::Constant {
        declaration: bin.bin_int,
        levels: Vec::new(),
    });
    let two_t = arena.insert(Term::Two);

    // 1. Inductive IeeeFormat := Fmt32 | Fmt64
    let fmt_ty = push_inductive(arena, declarations, PlainData::new(vec![vec![], vec![]])?)?;
    let (fmt_32, fmt_64, fmt_rec) = (fmt_ty + 1, fmt_ty + 2, fmt_ty + 3);

    // 2. Inductive IeeeRoundDir := DirRNE | DirRTZ | DirRTP | DirRTN
    let dir_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![], vec![], vec![], vec![]])?,
    )?;
    let (dir_rne, dir_rtz, dir_rtp, dir_rtn, dir_rec) =
        (dir_ty + 1, dir_ty + 2, dir_ty + 3, dir_ty + 4, dir_ty + 5);

    // 3. Inductive DecodedFin := MkDecFin BinPos BinInt   (sig * 2^exp)
    let dec_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(pos_t),
            PlainField::Payload(bi_t),
        ]])?,
    )?;
    let (dec_mk, dec_rec) = (dec_ty + 1, dec_ty + 2);

    // 4. Inductive ShrRoundRes := MkShr BinInt Two Two   (q_opt, half, sticky)
    let shr_type = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bi_t),
            PlainField::Payload(two_t),
            PlainField::Payload(two_t),
        ]])?,
    )?;
    let (shr_mk, shr_rec) = (shr_type + 1, shr_type + 2);

    // 5. Inductive ExactProd := EPNaN | EPInf Two | EPZero Two | EPFin Two BinPos BinInt
    let ep_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![
            vec![],
            vec![PlainField::Payload(two_t)],
            vec![PlainField::Payload(two_t)],
            vec![
                PlainField::Payload(two_t),
                PlainField::Payload(pos_t),
                PlainField::Payload(bi_t),
            ],
        ])?,
    )?;
    let (ep_nan, ep_inf, ep_zero, ep_fin, ep_rec) =
        (ep_ty + 1, ep_ty + 2, ep_ty + 3, ep_ty + 4, ep_ty + 5);

    // 6. pos_bit_len : BinPos -> BinPos
    let pos_bit_len = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let prec = (decl_level bin.pos_rec, 0);
        (arrow (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [x: pos_type] {
            let step = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [_r: pos_type, ih: pos_type] (call arith.pos_succ, (var ih)))));
            (apply prec, (lam [_: pos_type] pos_type), (decl bin.pos_one), (expr step(builder)), (expr step(builder)),
                (var x))
        })
    }?;

    // 7. count_double : Count -> Count; pos_to_count : BinPos -> Count
    let count_double = define_term! { arena, declarations,
        let ct = (decl basic.count);
        let crec = (decl_level basic.count_rec, 0);
        (arrow (decl basic.count), (decl basic.count))
        := (lam [c: ct] {
            let cs = (lam [_k: ct, ih: ct] (call basic.count_s, (call basic.count_s, (var ih))));
            (apply crec, (lam [_: ct] ct), (decl basic.count_z), cs, (var c))
        })
    }?;

    let pos_to_count = define_term! { arena, declarations,
        let pos_type = (decl bin.bin_pos);
        let ct = (decl basic.count);
        let prec = (decl_level bin.pos_rec, 0);
        (arrow (decl bin.bin_pos), (decl basic.count))
        := (lam [n: pos_type] {
            let lambda_term_0 = (lam [_r: pos_type, ih: ct] (call count_double, (var ih)));
            let c1s = (lam [_r: pos_type, ih: ct] (call basic.count_s, (call count_double, (var ih))));
            (apply prec, (lam [_: pos_type] ct), (call basic.count_s, (decl basic.count_z)), lambda_term_0, c1s, (var n))
        })
    }?;

    // 8. shr_loop : Count -> BinInt -> Two -> Two -> ShrRoundRes
    //    Tail-recursive right shift by `n` bits maintaining `(q_opt, half_bit, sticky_bit)`.
    let shr_loop = define_term! { arena, declarations, |builder|
            let ct = (decl basic.count);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let two = (two);
            let shr = (decl shr_type);
            let crec = (decl_level basic.count_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            (arrow (decl basic.count), (decl bin.bin_int), (two), (two), (decl shr_type))
            := {
                let function_type = (arrow bi, two, two, shr);
                (lam [n: ct] {
                    let cz = (expr bind_lams(builder, &[("q", bi), ("h", two), ("s", two)], |builder| {
                        kernel_term!(builder, (call shr_mk, (var q), (var h), (var s)))
                    }));
                    let p_step = (expr |builder: &Builder<'_>, bit: TermHandle| kernel_term!(builder, (expr bind_lams(builder, &[("r", pos_type), ("_ihp", shr)], |builder| {
                            kernel_term!(builder, (apply (var ih), (call bin.bin_pos_ctor, (var r)), bit,
        (expr two_or(builder, kernel_term!(builder, (var h)), kernel_term!(builder, (var s))))))
                        }))));
                    let cs = (expr bind_lams(
                        builder,
                        &[("_k", ct), ("ih", function_type), ("q", bi), ("h", two), ("s", two)],
                        |builder| {
                            let mb = kernel_term!(builder, (lam [_: bi] shr));
                            let b0 = kernel_term!(builder, (apply (var ih), (decl bin.bin_zero), (two_zero),
        (expr two_or(builder, kernel_term!(builder, (var h)), kernel_term!(builder, (var s))))));
                            let bp = kernel_term!(builder, (lam [a: pos_type] {
        let multi_argument_application_1 = (apply (var ih), (decl bin.bin_zero), (two_one),
            (expr two_or(builder, kernel_term!(builder, (var h)), kernel_term!(builder, (var s)))));
        (apply prec, (lam [_: pos_type] shr), multi_argument_application_1, (expr p_step(builder, kernel_term!(builder, (two_zero)))),
            (expr p_step(builder, kernel_term!(builder, (two_one)))), (var a))
    }));
                            let bn = kernel_term!(builder, (lam [_a: pos_type] (call shr_mk, (decl bin.bin_zero), (two_zero), (two_one))));
                            kernel_term!(builder, (apply brec, mb, b0, bp, bn, (var q)))
                        },
                    ));
                    (apply crec, (lam [_: ct] function_type), cz, cs, (var n))
                })
            }
        }?;

    // 9. ieee_decode : IeeeFormat -> BinPos -> DecodedFin
    //    Decodes a nonzero finite magnitude `mag` in format `fmt` into `sig * 2^exp`.
    let ieee_decode = define_term! { arena, declarations, |builder|
            let ft = (decl fmt_ty);
            let pos_type = (decl bin.bin_pos);
            let sb = (decl basic.split_bits_ty);
            let bl = (decl basic.bit_list);
            let dt = (decl dec_ty);
            let frec = (decl_level fmt_rec, 0);
            let srec = (decl_level basic.split_bits_rec, 0);
            (arrow (decl fmt_ty), (decl bin.bin_pos), (decl dec_ty))
            := {
                let decode_fmt = (expr |builder: &Builder<'_>, frac_bits: u32, emin_abs: u128, bias_pm1: u128| kernel_term!(builder, {
        let c_fb = (expr count_lit(builder, basic.count_z, basic.count_s, frac_bits));
        let emin = (expr bi_lit(builder, bin, true, emin_abs));
        let bias = (expr bi_lit(builder, bin, false, bias_pm1));
        let br_f = (lam [eb: pos_type, frac: bl]
            (call dec_mk, (call basic.prepend_bits, (var frac), (decl bin.pos_one)),
                (call arith.bin_sub, (call bin.bin_pos_ctor, (var eb)), bias)));
        (apply srec, (lam [_: sb] dt), (lam [q: pos_type] (call dec_mk, (var q), emin)), br_f,
            (call basic.split_bits, c_fb, (var mag)))
    }));
                (lam [fmt: ft, mag: pos_type]
                    (apply frec, (lam [_: ft] dt), (expr decode_fmt(builder, 23, 149, 150)),
                        (expr decode_fmt(builder, 52, 1074, 1075)), (var fmt)))
            }
        }?;

    // 10. dir_round_up : IeeeRoundDir -> Two -> Two -> Two -> Two -> Two
    //     (dir, neg, q_odd, half, sticky) -> whether to increment magnitude.
    let dir_round_up = define_term! { arena, declarations, |builder|
        let two = (two);
        let dt = (decl dir_ty);
        let drec = (decl_level dir_rec, 0);
        (arrow (decl dir_ty), two, two, two, two, two)
        := (lam [dir: dt, neg: two, q_odd: two, half: two, sticky: two] {
            let inexact = (expr two_or(builder, kernel_term!(builder, (var half)), kernel_term!(builder, (var sticky))));
            let rne = (expr two_and(
                                    builder,
                                    kernel_term!(builder, (var half)),
                                    two_or(builder, kernel_term!(builder, (var sticky)), kernel_term!(builder, (var q_odd))),
                                ));
            let rtp = (expr two_and(builder, two_not(builder, kernel_term!(builder, (var neg))), inexact));
            let rtn = (expr two_and(builder, kernel_term!(builder, (var neg)), inexact));
            (apply drec, (lam [_: dt] two), rne, (two_zero), rtp, rtn, (var dir))
        })
    }?;

    // 11. dir_overflow : IeeeRoundDir -> Two -> BinPos -> IeeeMeaning
    //     Returns ±Inf or ±max_fin_mag according to IEEE-754 rounding direction.
    let dir_overflow = define_term! { arena, declarations,
        let dt = (decl dir_ty);
        let two = (two);
        let pos_type = (decl bin.bin_pos);
        let meaning_type = (decl ieee.ieee_meaning);
        let drec = (decl_level dir_rec, 0);
        (arrow (decl dir_ty), (two), (decl bin.bin_pos), (decl ieee.ieee_meaning))
        := (lam [dir: dt, neg: two, max_mag: pos_type] {
            let cm = (lam [_: two] meaning_type);
            let signed_max = (case_two cm, (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var max_mag))),
                (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var max_mag))), (var neg));
            (apply drec, (lam [_: dt] meaning_type),
                (case_two cm, (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), (var neg)), signed_max,
                (case_two cm, (decl ieee.ieee_pos_inf), (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var max_mag))),
                    (var neg)),
                (case_two cm, (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var max_mag))), (decl ieee.ieee_neg_inf),
                    (var neg)),
                (var dir))
        })
    }?;

    // 11b. Single-pass significand scanner:
    //      Inductive ScanState := MkScan Count BinPos Two Two BinInt
    //        (rem_bits_to_fill, top_q, half_bit, sticky_bit, dropped_count)
    //      Visits `sig : BinPos` EXACTLY ONCE from MSB to LSB via `pos_rec`!
    let count_t = arena.insert(Term::Constant {
        declaration: basic.count,
        levels: Vec::new(),
    });
    let scan_type = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(count_t),
            PlainField::Payload(pos_t),
            PlainField::Payload(two_t),
            PlainField::Payload(two_t),
            PlainField::Payload(bi_t),
        ]])?,
    )?;
    let (scan_mk, scan_rec) = (scan_type + 1, scan_type + 2);

    let count_to_bin = define_term! { arena, declarations,
        let ct = (decl basic.count);
        let bi = (decl bin.bin_int);
        let crec = (decl_level basic.count_rec, 0);
        (arrow (decl basic.count), (decl bin.bin_int))
        := (lam [c: ct] {
            let cs = (lam [_k: ct, ih: bi] (call arith.bin_succ, (var ih)));
            (apply crec, (lam [_: ct] bi), (decl bin.bin_zero), cs, (var c))
        })
    }?;

    // scan_sig : Count -> BinPos -> ScanState
    //   `scan_sig (p - 1) sig` extracts top `p` bits, half bit, sticky bit, and dropped bit count
    //   in ONE single pass over `sig` (zero call-by-name duplication of `sig`!).
    let scan_signature = define_term! { arena, declarations, |builder|
            let ct = (decl basic.count);
            let pos_type = (decl bin.bin_pos);
            let bi = (decl bin.bin_int);
            let two = (two);
            let sc = (decl scan_type);
            let prec = (decl_level bin.pos_rec, 0);
            let screc = (decl_level scan_rec, 0);
            let crec = (decl_level basic.count_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            (arrow (decl basic.count), (decl bin.bin_pos), (decl scan_type))
            := {
                let step_rem_zero = (expr |builder: &Builder<'_>, is_one: bool| kernel_term!(builder, {
        let d_z = (call scan_mk, (decl basic.count_z), (var q),
            (expr if is_one {
                                kernel_term!(builder, (two_one))
                            } else {
                                kernel_term!(builder, (two_zero))
                            }),
            (two_zero), (call bin.bin_pos_ctor, (decl bin.pos_one)));
        let d_p = (lam [d: pos_type]
            (call scan_mk, (decl basic.count_z), (var q), (var h),
                (expr if is_one {
                                    kernel_term!(builder, (two_one))
                                } else {
                                    kernel_term!(builder, (var s))
                                }),
                (call bin.bin_pos_ctor, (call arith.pos_succ, (var d)))));
        (apply brec, (lam [_: bi] sc), d_z, d_p,
            (lam [_: pos_type] (call scan_mk, (decl basic.count_z), (var q), (var h), (var s), (var dr))), (var dr))
    }));
                let step_rem_succ = (expr |builder: &Builder<'_>, is_one: bool| kernel_term!(builder, (expr bind_lams(builder, &[("k", ct), ("_ihc", sc)], |builder| {
                        let ctor = if is_one { bin.pos_x1 } else { bin.pos_x0 };
                        let next_q = kernel_term!(builder, (call ctor, (var q)));
                        kernel_term!(builder, (call scan_mk, (var k), next_q, (two_zero), (two_zero), (decl bin.bin_zero)))
                    }))));
                let step = (expr |builder: &Builder<'_>, is_one: bool| kernel_term!(builder, (expr bind_lams(builder, &[("_r", pos_type), ("ih", sc)], |builder| {
                        let msc = kernel_term!(builder, (lam [_: sc] sc));
                        let br = bind_lams(
                            builder,
                            &[
                                ("rem", ct),
                                ("q", pos_type),
                                ("h", two),
                                ("s", two),
                                ("dr", bi),
                            ],
                            |builder| {
                                let mc = kernel_term!(builder, (lam [_: ct] sc));
                                let c_z = step_rem_zero(builder, is_one);
                                let c_s = step_rem_succ(builder, is_one);
                                kernel_term!(builder, (apply crec, mc, c_z, c_s, (var rem)))
                            },
                        );
                        kernel_term!(builder, (apply screc, msc, br, (var ih)))
                    }))));
                (expr bind_lams(builder, &[("pm1", ct), ("sig", pos_type)], |builder| {
                    let mp = kernel_term!(builder, (lam [_: pos_type] sc));
                    let base = kernel_term!(builder, (call scan_mk, (var pm1), (decl bin.pos_one), (two_zero), (two_zero), (decl bin.bin_zero)));
                    kernel_term!(builder, (apply prec, mp, base, (expr step(builder, false)), (expr step(builder, true)), (var sig)))
                }))
            }
        }?;

    // 12. ieee_round_dyadic_fmt : (per-format helper)
    //     Round `(-1)^neg * (sig + eps) * 2^exp` in ONE single pass over `sig`.
    let round_dyadic_for = |builder: &Builder<'_>,
                            p_bits: u128,
                            frac_bits: u32,
                            emin_sub_abs: u128,
                            emax_unbiased: u128,
                            bias_pm1: u128,
                            max_fin_mag: u128| {
        kernel_term!(builder, {
                    let pos_type = (decl bin.bin_pos);
                    let bi = (decl bin.bin_int);
                    let ct = (decl basic.count);
                    let two = (two);
                    let meaning_type = (decl ieee.ieee_meaning);
                    let shr = (decl shr_type);
                    let sb = (decl basic.split_bits_ty);
                    let bl_ty = (decl basic.bit_list);
                    let brec = (decl_level bin.bin_int_rec, 0);
                    let prec = (decl_level bin.pos_rec, 0);
                    let shrec = (decl_level shr_rec, 0);
                    let crec = (decl_level basic.count_rec, 0);
                    let srec = (decl_level basic.split_bits_rec, 0);
                    let p_pos = (expr pos_lit(builder, bin, p_bits));
                    let emin = (expr bi_lit(builder, bin, true, emin_sub_abs));
                    let emax = (expr bi_lit(builder, bin, false, emax_unbiased));
                    let bias = (expr bi_lit(builder, bin, false, bias_pm1));
                    let two_p = (expr pos_lit(builder, bin, 1u128 << p_bits));
                    let two_pm1 = (expr pos_lit(builder, bin, 1u128 << (p_bits - 1)));
                    let max_mag = (expr pos_lit(builder, bin, max_fin_mag));
                    let c_fb = (expr count_lit(builder, basic.count_z, basic.count_s, frac_bits));
                    let emit_in_range_or_ov = (expr |builder: &Builder<'_>, qf: TermHandle, ef: TermHandle| kernel_term!(builder, {
            let in_range = {
                let norm_mag = {
                    let bp2 = (lam [be: pos_type]
                        (apply srec, (lam [_: sb] pos_type), (lam [x: pos_type] (var x)),
                            (lam [_h: pos_type, fr: bl_ty] (call basic.prepend_bits, (var fr), (var be))),
                            (call basic.split_bits, c_fb, (shift qf, 0, 1))));
                    (apply brec, (lam [_: bi] pos_type), qf, bp2, (lam [_: pos_type] (shift qf, 0, 1)),
                        (call arith.bin_add, ef, bias))
                };
                let signed_fin = (lam [mag_: pos_type]
                    (case_two (lam [_: two] meaning_type), (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var mag_))),
                        (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var mag_))), (var neg)));
                (apply signed_fin, (case_two (lam [_: two] pos_type), norm_mag, qf, (call bin.pos_lt, qf, two_pm1)))
            };
            (case_two (lam [_: two] meaning_type), in_range, (call dir_overflow, (var dir), (var neg), max_mag),
                (call bin.bin_lt, emax, ef))
        }));
                    let finalize_pos = (expr |builder: &Builder<'_>,
                                    q: TermHandle,
                                    target_exp: TermHandle,
                                    half: TermHandle,
                                    sticky: TermHandle| kernel_term!(builder, {
            let q_odd = (apply prec, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                (lam [_: pos_type, _: two] (two_one)), q);
            let br_no = (expr emit_in_range_or_ov(builder, q, target_exp));
            let br_up = {
                let q1_lam = (lam [q1: pos_type] {
                    let te1 = (shift target_exp, 0, 1);
                    (case_two (lam [_: two] meaning_type), (expr emit_in_range_or_ov(builder, kernel_term!(builder, (var q1)), te1)),
                        (expr emit_in_range_or_ov(builder, two_pm1, kernel_term!(builder, (call arith.bin_succ, te1)))),
                        (call bin.pos_eq, (var q1), two_p))
                });
                (apply q1_lam, (call arith.pos_succ, q))
            };
            (case_two (lam [_: two] meaning_type), br_no, br_up,
                (call dir_round_up, (var dir), (var neg), q_odd, half, sticky))
        }));
                    let br_scan = (lam [rem: ct, q: pos_type, h: two, s: two, dr: bi] {
                        let d_zero = (expr finalize_pos(
                                        builder,
                                        kernel_term!(builder, (var q)),
                                        emin,
                                        kernel_term!(builder, (var h)),
                                        two_or(builder, kernel_term!(builder, (var s)), kernel_term!(builder, (var in_sticky))),
                                    ));
                        let d_pos = (lam [avail: pos_type] {
                            let exp_q_1 = (call arith.bin_add, (var exp), (var dr));
                            let rem_z = (expr finalize_pos(
                                            builder,
                                            kernel_term!(builder, (var q)),
                                            exp_q_1,
                                            kernel_term!(builder, (var h)),
                                            two_or(builder, kernel_term!(builder, (var s)), kernel_term!(builder, (var in_sticky))),
                                        ));
                            let rem_s = (lam [_k: ct, _ihc: meaning_type] {
                                let rem_bi = (call count_to_bin, (var rem));
                                let exp_q_2 = (call arith.bin_add, (var exp), (var dr));
                                let use_avail = (expr finalize_pos(
                                                    builder,
                                                    kernel_term!(builder, (call basic.prepend_zeros, (call pos_to_count, (var avail)), (var q))),
                                                    emin,
                                                    kernel_term!(builder, (var h)),
                                                    two_or(
                                                        builder,
                                                        kernel_term!(builder, (var s)),
                                                        kernel_term!(builder, (var in_sticky)),
                                                    ),
                                                ));
                                let use_rem = (expr finalize_pos(
                                                    builder,
                                                    kernel_term!(builder, (call basic.prepend_zeros, (var rem), (var q))),
                                                    kernel_term!(builder, (call arith.bin_sub, exp_q_2, rem_bi)),
                                                    kernel_term!(builder, (var h)),
                                                    two_or(
                                                        builder,
                                                        kernel_term!(builder, (var s)),
                                                        kernel_term!(builder, (var in_sticky)),
                                                    ),
                                                ));
                                (case_two (lam [_: two] meaning_type), use_rem, use_avail,
                                    (call bin.bin_lt, (call bin.bin_pos_ctor, (var avail)), rem_bi))
                            });
                            (apply crec, (lam [_: ct] meaning_type), rem_z, rem_s, (var rem))
                        });
                        let d_neg = (lam [rsh: pos_type] {
                            let near = (call shr_loop, (call pos_to_count, (var rsh)), (call bin.bin_pos_ctor, (var q)), (two_zero),
                                (expr two_or(
                                                    builder,
                                                    kernel_term!(builder, (var h)),
                                                    two_or(
                                                        builder,
                                                        kernel_term!(builder, (var s)),
                                                        kernel_term!(builder, (var in_sticky)),
                                                    ),
                                                )));
                            let shr_res = (case_two (lam [_: two] shr), near, (call shr_mk, (decl bin.bin_zero), (two_zero), (two_one)),
                                (call bin.pos_lt, p_pos, (var rsh)));
                            let finish_sub = (lam [q_opt: bi, half: two, sticky: two] {
                                let cm = (lam [_: two] meaning_type);
                                let min_sub = (case_two cm, (call ieee.ieee_finite, (call bin.bin_pos_ctor, (decl bin.pos_one))),
                                    (call ieee.ieee_finite, (call bin.bin_neg_ctor, (decl bin.pos_one))), (var neg));
                                let b_z = (case_two cm, (case_two cm, (call ieee.ieee_finite, (decl bin.bin_zero)), (decl ieee.ieee_neg_zero), (var neg)),
                                    min_sub,
                                    (call dir_round_up, (var dir), (var neg), (two_zero), (var half), (var sticky)));
                                let b_p = (lam [qs: pos_type]
                                    (expr finalize_pos(
                                                            builder,
                                                            kernel_term!(builder, (var qs)),
                                                            emin,
                                                            kernel_term!(builder, (var half)),
                                                            kernel_term!(builder, (var sticky)),
                                                        )));
                                (apply brec, (lam [_: bi] meaning_type), b_z, b_p, (lam [_: pos_type] (decl ieee.ieee_nan)), (var q_opt))
                            });
                            (apply shrec, (lam [_: shr] meaning_type), finish_sub, shr_res)
                        });
                        (apply brec, (lam [_: bi] meaning_type), d_zero, d_pos, d_neg,
                            (call arith.bin_sub, (call arith.bin_add, (var exp), (var dr)), emin))
                    });
                    (apply (decl_level scan_rec, 0), (lam [_: (decl scan_type)] meaning_type), br_scan,
                        (call scan_signature, c_fb, (var sig)))
                })
    };

    let ieee_round_dyadic = define_term! { arena, declarations, |builder|
        let ft = (decl fmt_ty);
        let dt = (decl dir_ty);
        let two = (two);
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let meaning_type = (decl ieee.ieee_meaning);
        let frec = (decl_level fmt_rec, 0);
        (arrow (decl fmt_ty), (decl dir_ty), (two), (decl bin.bin_pos), (decl bin.bin_int), (two),
            (decl ieee.ieee_meaning))
        := (lam [fmt: ft, dir: dt, neg: two, sig: pos_type, exp: bi, in_sticky: two]
            (apply frec, (lam [_: ft] meaning_type),
                (expr round_dyadic_for(
                                                builder,
                                                24,
                                                23,
                                                149,
                                                104,
                                                150,
                                                0x7f7f_ffff,
                                            )),
                (expr round_dyadic_for(
                                                builder,
                                                53,
                                                52,
                                                1074,
                                                971,
                                                1075,
                                                0x7fef_ffff_ffff_ffff,
                                            )),
                (var fmt)))
    }?;

    // 13. cancel_zero : IeeeRoundDir -> IeeeMeaning
    //     Opposite-sign exact cancellation yields `-0.0` iff `dir == DirRTN`, else `+0.0`.
    let cancel_zero = define_term! { arena, declarations,
        let dt = (decl dir_ty);
        let meaning_type = (decl ieee.ieee_meaning);
        let drec = (decl_level dir_rec, 0);
        let pz = (call ieee.ieee_finite, (decl bin.bin_zero));
        (arrow (decl dir_ty), (decl ieee.ieee_meaning))
        := (lam [dir: dt]
            (apply drec, (lam [_: dt] meaning_type), pz, pz, pz, (decl ieee.ieee_neg_zero), (var dir)))
    }?;

    // 14. add_dyadic_ordered :
    //     (fmt, dir, neg1, sig1, exp1, neg2, sig2, exp2) -> IeeeMeaning
    //     Assumes `exp1 >= exp2`!
    let add_dyadic_ordered = define_term! { arena, declarations, |builder|
            let ft = (decl fmt_ty);
            let dt = (decl dir_ty);
            let two = (two);
            let pos_type = (decl bin.bin_pos);
            let bi = (decl bin.bin_int);
            let meaning_type = (decl ieee.ieee_meaning);
            let frec = (decl_level fmt_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            (arrow (decl fmt_ty), (decl dir_ty), (two), (decl bin.bin_pos), (decl bin.bin_int), (two), (decl bin.bin_pos),
                (decl bin.bin_int), (decl ieee.ieee_meaning))
            := (lam [fmt: ft, dir: dt, neg1: two, sig1: pos_type, exp1: bi, neg2: two, sig2: pos_type, exp2: bi] {
                let combine_exact = (expr |builder: &Builder<'_>, s1: TermHandle| kernel_term!(builder, {
        let same = (expr two_not(
                                                            builder,
                                                            two_xor(
                                                                builder,
                                                                kernel_term!(builder, (var neg1)),
                                                                kernel_term!(builder, (var neg2)),
                                                            ),
                                                        ));
        let br_opp = (apply brec, (lam [_: bi] meaning_type), (call cancel_zero, (var dir)),
            (lam [r: pos_type]
                (call ieee_round_dyadic, (var fmt), (var dir), (var neg1), (var r), (var exp2), (two_zero))),
            (lam [r: pos_type]
                (call ieee_round_dyadic, (var fmt), (var dir), (var neg2), (var r), (var exp2), (two_zero))),
            (call arith.pos_sub_int, s1, (var sig2)));
        (case_two (lam [_: two] meaning_type), br_opp,
            (call ieee_round_dyadic, (var fmt), (var dir), (var neg1), (call arith.pos_add, s1, (var sig2)), (var exp2),
                (two_zero)),
            same)
    }));
                let d_zero = (expr combine_exact(builder, kernel_term!(builder, (var sig1))));
                let d_pos = (lam [d: pos_type] {
                    let pad_p = (apply frec, (lam [_: ft] pos_type), (expr pos_lit(builder, bin, 27)), (expr pos_lit(builder, bin, 56)),
                        (var fmt));
                    let br_near = (expr combine_exact(
                                                        builder,
                                                        kernel_term!(builder, (call basic.prepend_zeros, (call pos_to_count, (var d)), (var sig1))),
                                                    ));
                    let br_far = {
                        let pad_ct = (apply frec, (lam [_: ft] (decl basic.count)),
                            (expr count_lit(
                                                                    builder,
                                                                    basic.count_z,
                                                                    basic.count_s,
                                                                    27,
                                                                )),
                            (expr count_lit(
                                                                    builder,
                                                                    basic.count_z,
                                                                    basic.count_s,
                                                                    56,
                                                                )),
                            (var fmt));
                        let pad_bi = (apply frec, (lam [_: ft] bi), (expr bi_lit(builder, bin, false, 27)), (expr bi_lit(builder, bin, false, 56)),
                            (var fmt));
                        let s1_hi = (call basic.prepend_zeros, pad_ct, (var sig1));
                        let same = (expr two_not(
                                                            builder,
                                                            two_xor(
                                                                builder,
                                                                kernel_term!(builder, (var neg1)),
                                                                kernel_term!(builder, (var neg2)),
                                                            ),
                                                        ));
                        let s1_adj = (case_two (lam [_: two] pos_type),
                            (apply brec, (lam [_: bi] pos_type), (decl bin.pos_one), (lam [r: pos_type] (var r)),
                                (lam [_: pos_type] (decl bin.pos_one)), (call arith.pos_pred_int, s1_hi)),
                            s1_hi, same);
                        (call ieee_round_dyadic, (var fmt), (var dir), (var neg1), s1_adj, (call arith.bin_sub, (var exp1), pad_bi),
                            (two_one))
                    };
                    (case_two (lam [_: two] meaning_type), br_near, br_far,
                        (call bin.pos_lt, (call arith.pos_add, (call pos_bit_len, (var sig2)), pad_p), (var d)))
                });
                (apply brec, (lam [_: bi] meaning_type), d_zero, d_pos, (lam [_: pos_type] (decl ieee.ieee_nan)),
                    (call arith.bin_sub, (var exp1), (var exp2)))
            })
        }?;

    // 15. add_dyadic : swaps if `exp1 < exp2`, then calls `add_dyadic_ordered`.
    let add_dyadic = define_theorem! { arena, declarations,
        let dt = (decl dir_ty);
        let two = (two);
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let meaning_type = (decl ieee.ieee_meaning);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), (two), (decl bin.bin_pos), (decl bin.bin_int), (two), (decl bin.bin_pos),
            (decl bin.bin_int), (decl ieee.ieee_meaning))
        := (lam [dir: dt, neg1: two, sig1: pos_type, exp1: bi, neg2: two, sig2: pos_type, exp2: bi]
            (case_two (lam [_: two] meaning_type),
                (call add_dyadic_ordered, (var fmt), (var dir), (var neg1), (var sig1), (var exp1), (var neg2), (var sig2),
                    (var exp2)),
                (call add_dyadic_ordered, (var fmt), (var dir), (var neg2), (var sig2), (var exp2), (var neg1), (var sig1),
                    (var exp1)),
                (call bin.bin_lt, (var exp1), (var exp2))))
    }?;

    // 16. ieee_add_ep : IeeeFormat -> IeeeRoundDir -> ExactProd -> IeeeMeaning -> IeeeMeaning
    //     Unified exact-dyadic/special addition `ep + c` used by BOTH `ieee_add` AND `ieee_fma`!
    let ieee_add_ep = define_term! { arena, declarations, |builder|
            let ft = (decl fmt_ty);
            let dt = (decl dir_ty);
            let ep = (decl ep_ty);
            let meaning_type = (decl ieee.ieee_meaning);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let dec = (decl dec_ty);
            let two = (two);
            let eprec = (decl_level ep_rec, 0);
            let irec = (decl_level ieee.ieee_meaning_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            let drec = (decl_level dec_rec, 0);
            (arrow (decl fmt_ty), (decl dir_ty), (decl ep_ty), (decl ieee.ieee_meaning), (decl ieee.ieee_meaning))
            := {
                let build_c_inf = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [np: two] {
        let cm = (lam [_: two] meaning_type);
        (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan),
            (case_two cm, (decl ieee.ieee_nan), (decl ieee.ieee_neg_inf), (var np)),
            (case_two cm, (decl ieee.ieee_pos_inf), (decl ieee.ieee_nan), (var np)),
            (case_two cm, (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), (var np)),
            (lam [_q: bi]
                (case_two (lam [_: two] meaning_type), (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), (var np))),
            (var rhs))
    })));
                let build_c_zero = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [np: two] {
        let r_fin = (lam [q: bi] {
            let q_z = (case_two (lam [_: two] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)),
                (call cancel_zero, (var dir)), (var np));
            (apply brec, (lam [_: bi] meaning_type), q_z,
                (lam [a: pos_type] (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var a)))),
                (lam [a: pos_type] (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var a)))), (var q))
        });
        (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan), (decl ieee.ieee_neg_inf),
            (decl ieee.ieee_pos_inf),
            (case_two (lam [_: two] meaning_type), (call cancel_zero, (var dir)), (decl ieee.ieee_neg_zero), (var np)),
            r_fin, (var rhs))
    })));
                let build_add_mag = (expr |builder: &Builder<'_>, r_neg: TermHandle| kernel_term!(builder, (lam [a: pos_type] {
        let br = (expr bind_lams(builder, &[("sr", pos_type), ("er", bi)], |builder| {
                            kernel_term!(builder, (call add_dyadic, (var fmt), (var dir), (var np), (var sp), (var ep_), r_neg, (var sr), (var er)))
                        }));
        (apply drec, (lam [_: dec] meaning_type), br, (call ieee_decode, (var fmt), (var a)))
    })));
                let build_c_fin = (expr |builder: &Builder<'_>| kernel_term!(builder, (expr bind_lams(
                        builder,
                        &[("np", two), ("sp", pos_type), ("ep_", bi)],
                        |builder| {
                            let round_lhs = kernel_term!(builder, (call ieee_round_dyadic, (var fmt), (var dir), (var np), (var sp), (var ep_), (two_zero)));
                            let mi = kernel_term!(builder, (lam [_: meaning_type] meaning_type));
                            let r_fin = kernel_term!(builder, (lam [q: bi]
        (apply brec, (lam [_: bi] meaning_type),
            (call ieee_round_dyadic, (var fmt), (var dir), (var np), (var sp), (var ep_), (two_zero)),
            (expr build_add_mag(builder, kernel_term!(builder, (two_zero)))),
            (expr build_add_mag(builder, kernel_term!(builder, (two_one)))), (var q))));
                            kernel_term!(builder, (apply irec, mi, (decl ieee.ieee_nan), (decl ieee.ieee_neg_inf), (decl ieee.ieee_pos_inf), round_lhs, r_fin,
        (var rhs)))
                        },
                    ))));
                (expr bind_lams(
                    builder,
                    &[("fmt", ft), ("dir", dt), ("lhs", ep), ("rhs", meaning_type)],
                    |builder| {
                        let mep = kernel_term!(builder, (lam [_: ep] meaning_type));
                        kernel_term!(builder, (apply eprec, mep, (decl ieee.ieee_nan), (expr build_c_inf(builder)), (expr build_c_zero(builder)),
        (expr build_c_fin(builder)), (var lhs)))
                    },
                ))
            }
        }?;

    // 17. meaning_to_ep : IeeeFormat -> IeeeMeaning -> ExactProd
    let meaning_to_ep = define_theorem! { arena, declarations, |builder|
            let meaning_type = (decl ieee.ieee_meaning);
            let bi = (decl bin.bin_int);
            let pos_type = (decl bin.bin_pos);
            let dec = (decl dec_ty);
            let ep = (decl ep_ty);
            let irec = (decl_level ieee.ieee_meaning_rec, 0);
            let brec = (decl_level bin.bin_int_rec, 0);
            let drec = (decl_level dec_rec, 0);
            [fmt: (decl fmt_ty)]
            => (arrow (decl ieee.ieee_meaning), (decl ep_ty))
            := (lam [x: meaning_type] {
                let c_fin = (lam [q: bi] {
                    let mk = (expr |builder: &Builder<'_>, neg: TermHandle| kernel_term!(builder, (lam [a: pos_type] {
        let br = (lam [s: pos_type, e: bi] (call ep_fin, neg, (var s), (var e)));
        (apply drec, (lam [_: dec] ep), br, (call ieee_decode, (var fmt), (var a)))
    })));
                    (apply brec, (lam [_: bi] ep), (call ep_zero, (two_zero)), (expr mk(builder, kernel_term!(builder, (two_zero)))),
                        (expr mk(builder, kernel_term!(builder, (two_one)))), (var q))
                });
                (apply irec, (lam [_: meaning_type] ep), (decl ep_nan), (call ep_inf, (two_one)), (call ep_inf, (two_zero)),
                    (call ep_zero, (two_one)), c_fin, (var x))
            })
        }?;

    // 18. exact_mul_ep : IeeeFormat -> IeeeMeaning -> IeeeMeaning -> ExactProd
    let exact_mul_ep = define_term! { arena, declarations, |builder|
            let ft = (decl fmt_ty);
            let meaning_type = (decl ieee.ieee_meaning);
            let pos_type = (decl bin.bin_pos);
            let bi = (decl bin.bin_int);
            let two = (two);
            let ep = (decl ep_ty);
            let eprec = (decl_level ep_rec, 0);
            (arrow (decl fmt_ty), (decl ieee.ieee_meaning), (decl ieee.ieee_meaning), (decl ep_ty))
            := {
                let build_a_inf = (expr |builder: &Builder<'_>, mep: TermHandle| kernel_term!(builder, (lam [na: two] {
        let b_inf = (lam [nb: two]
            (call ep_inf, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb))))));
        let b_fin = (expr bind_lams(
                            builder,
                            &[("nb", two), ("_sb", pos_type), ("_eb", bi)],
                            |builder| {
                                kernel_term!(builder, (call ep_inf, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb))))))
                            },
                        ));
        (apply eprec, mep, (decl ep_nan), b_inf, (lam [_nb: two] (decl ep_nan)), b_fin, (var lb))
    })));
                let build_a_zero = (expr |builder: &Builder<'_>, mep: TermHandle| kernel_term!(builder, (lam [na: two] {
        let b_zero = (lam [nb: two]
            (call ep_zero, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb))))));
        let b_fin = (expr bind_lams(
                            builder,
                            &[("nb", two), ("_sb", pos_type), ("_eb", bi)],
                            |builder| {
                                kernel_term!(builder, (call ep_zero, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb))))))
                            },
                        ));
        (apply eprec, mep, (decl ep_nan), (lam [_nb: two] (decl ep_nan)), b_zero, b_fin, (var lb))
    })));
                let build_a_fin = (expr |builder: &Builder<'_>, mep: TermHandle| kernel_term!(builder, (expr bind_lams(
                        builder,
                        &[("na", two), ("sa", pos_type), ("ea_", bi)],
                        |builder| {
                            let b_inf = kernel_term!(builder, (lam [nb: two]
        (call ep_inf, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb)))))));
                            let b_zero = kernel_term!(builder, (lam [nb: two]
        (call ep_zero, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb)))))));
                            let b_fin = bind_lams(
                                builder,
                                &[("nb", two), ("sb", pos_type), ("eb_", bi)],
                                |builder| {
                                    kernel_term!(builder, (call ep_fin, (expr two_xor(builder, kernel_term!(builder, (var na)), kernel_term!(builder, (var nb)))),
        (call arith.pos_mul, (var sa), (var sb)), (call arith.bin_add, (var ea_), (var eb_))))
                                },
                            );
                            kernel_term!(builder, (apply eprec, mep, (decl ep_nan), b_inf, b_zero, b_fin, (var lb)))
                        },
                    ))));
                (expr bind_lams(
                    builder,
                    &[("fmt", ft), ("a", meaning_type), ("b_", meaning_type)],
                    |builder| {
                        let ea = kernel_term!(builder, (call meaning_to_ep, (var fmt), (var a)));
                        let eb = kernel_term!(builder, (call meaning_to_ep, (var fmt), (var b_)));
                        let comb = bind_lams(builder, &[("la", ep), ("lb", ep)], |builder| {
                            let mep = kernel_term!(builder, (lam [_: ep] ep));
                            kernel_term!(builder, (apply eprec, mep, (decl ep_nan), (expr build_a_inf(builder, mep)), (expr build_a_zero(builder, mep)),
        (expr build_a_fin(builder, mep)), (var la)))
                        });
                        kernel_term!(builder, (apply comb, ea, eb))
                    },
                ))
            }
        }?;

    // 19. ieee_add : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_add = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let dt = (decl dir_ty);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), meaning_type, meaning_type, meaning_type)
        := (lam [dir: dt, a: meaning_type, b_: meaning_type]
            (call ieee_add_ep, (var fmt), (var dir), (call meaning_to_ep, (var fmt), (var a)), (var b_)))
    }?;

    // 20. ieee_sub : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_sub = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let dt = (decl dir_ty);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), meaning_type, meaning_type, meaning_type)
        := (lam [dir: dt, a: meaning_type, b_: meaning_type]
            (call ieee_add, (var fmt), (var dir), (var a), (call basic.ieee_negate, (var b_))))
    }?;

    // 21. ieee_mul : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_mul = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let dt = (decl dir_ty);
        let pos_type = (decl bin.bin_pos);
        let bi = (decl bin.bin_int);
        let two = (two);
        let ep = (decl ep_ty);
        let eprec = (decl_level ep_rec, 0);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), meaning_type, meaning_type, meaning_type)
        := (lam [dir: dt, a: meaning_type, b_: meaning_type] {
            let cm = (lam [_: two] meaning_type);
            let c_fin = (lam [n: two, s: pos_type, e: bi]
                (call ieee_round_dyadic, (var fmt), (var dir), (var n), (var s), (var e), (two_zero)));
            (apply eprec, (lam [_: ep] meaning_type), (decl ieee.ieee_nan),
                (lam [n: two] (case_two cm, (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), (var n))),
                (lam [n: two]
                    (case_two cm, (call ieee.ieee_finite, (decl bin.bin_zero)), (decl ieee.ieee_neg_zero), (var n))),
                c_fin, (call exact_mul_ep, (var fmt), (var a), (var b_)))
        })
    }?;

    // 22. ieee_fma : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_fma = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let dt = (decl dir_ty);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), meaning_type, meaning_type, meaning_type, meaning_type)
        := (lam [dir: dt, a: meaning_type, b_: meaning_type, c: meaning_type]
            (call ieee_add_ep, (var fmt), (var dir), (call exact_mul_ep, (var fmt), (var a), (var b_)), (var c)))
    }?;

    // 23. ieee_from_bin_int : IeeeFormat -> IeeeRoundDir -> BinInt -> IeeeMeaning
    let ieee_from_bin_int = define_theorem! { arena, declarations,
        let dt = (decl dir_ty);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let meaning_type = (decl ieee.ieee_meaning);
        let brec = (decl_level bin.bin_int_rec, 0);
        [fmt: (decl fmt_ty)]
        => (arrow (decl dir_ty), (decl bin.bin_int), (decl ieee.ieee_meaning))
        := (lam [dir: dt, n: bi]
            (apply brec, (lam [_: bi] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)),
                (lam [a: pos_type]
                    (call ieee_round_dyadic, (var fmt), (var dir), (two_zero), (var a), (decl bin.bin_zero), (two_zero))),
                (lam [a: pos_type]
                    (call ieee_round_dyadic, (var fmt), (var dir), (two_one), (var a), (decl bin.bin_zero), (two_zero))),
                (var n)))
    }?;

    Some(IeeeArithOps {
        fmt_ty,
        fmt_32,
        fmt_64,
        fmt_rec,
        dir_ty,
        dir_rne,
        dir_rtz,
        dir_rtp,
        dir_rtn,
        dir_rec,
        dec_ty,
        dec_mk,
        dec_rec,
        ieee_decode,
        ieee_round_dyadic,
        ieee_add,
        ieee_sub,
        ieee_mul,
        ieee_fma,
        ieee_from_bin_int,
        pos_bit_len,
        pos_to_count,
    })
}

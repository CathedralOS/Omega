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
    let shr_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bi_t),
            PlainField::Payload(two_t),
            PlainField::Payload(two_t),
        ]])?,
    )?;
    let (shr_mk, shr_rec) = (shr_ty + 1, shr_ty + 2);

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
    let pos_bit_len = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let prec = b.c_level(bin.pos_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| p);
                let step = |b: &Builder<'_>| {
                    b.lam("_r", p, |b| {
                        b.lam("ih", p, |b| b.app1(arith.pos_succ, b.var("ih")))
                    })
                };
                b.apps(prec, &[m, b.c0(bin.pos_one), step(b), step(b), b.var("x")])
            })
        },
    )?;

    // 7. count_double : Count -> Count; pos_to_count : BinPos -> Count
    let count_double = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(basic.count), b.c0(basic.count)),
        |b| {
            let ct = b.c0(basic.count);
            let crec = b.c_level(basic.count_rec, 0);
            b.lam("c", ct, |b| {
                let m = b.lam("_", ct, |_| ct);
                let cs = b.lam("_k", ct, |b| {
                    b.lam("ih", ct, |b| {
                        b.app1(basic.count_s, b.app1(basic.count_s, b.var("ih")))
                    })
                });
                b.apps(crec, &[m, b.c0(basic.count_z), cs, b.var("c")])
            })
        },
    )?;

    let pos_to_count = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(basic.count)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let ct = b.c0(basic.count);
            let prec = b.c_level(bin.pos_rec, 0);
            b.lam("n", p, |b| {
                let m = b.lam("_", p, |_| ct);
                let c1 = b.app1(basic.count_s, b.c0(basic.count_z));
                let c0 = b.lam("_r", p, |b| {
                    b.lam("ih", ct, |b| b.app1(count_double, b.var("ih")))
                });
                let c1s = b.lam("_r", p, |b| {
                    b.lam("ih", ct, |b| {
                        b.app1(basic.count_s, b.app1(count_double, b.var("ih")))
                    })
                });
                b.apps(prec, &[m, c1, c0, c1s, b.var("n")])
            })
        },
    )?;

    // 8. shr_loop : Count -> BinInt -> Two -> Two -> ShrRoundRes
    //    Tail-recursive right shift by `n` bits maintaining `(q_opt, half_bit, sticky_bit)`.
    let shr_loop = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(basic.count);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let shr = b.c0(shr_ty);
            b.arrow(ct, b.arrow(bi, b.arrow(two, b.arrow(two, shr))))
        },
        |b| {
            let ct = b.c0(basic.count);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let shr = b.c0(shr_ty);
            let crec = b.c_level(basic.count_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let fn_ty = b.arrow(bi, b.arrow(two, b.arrow(two, shr)));
            b.lam("n", ct, |b| {
                let m = b.lam("_", ct, |_| fn_ty);
                let cz = bind_lams(b, &[("q", bi), ("h", two), ("s", two)], |b| {
                    b.apps(b.c0(shr_mk), &[b.var("q"), b.var("h"), b.var("s")])
                });
                let p_step = |b: &Builder<'_>, bit: TermHandle| {
                    bind_lams(b, &[("r", p), ("_ihp", shr)], |b| {
                        b.apps(
                            b.var("ih"),
                            &[
                                b.app1(bin.bin_pos_ctor, b.var("r")),
                                bit,
                                two_or(b, b.var("h"), b.var("s")),
                            ],
                        )
                    })
                };
                let cs = bind_lams(
                    b,
                    &[("_k", ct), ("ih", fn_ty), ("q", bi), ("h", two), ("s", two)],
                    |b| {
                        let mb = b.lam("_", bi, |_| shr);
                        let b0 = b.apps(
                            b.var("ih"),
                            &[
                                b.c0(bin.bin_zero),
                                b.two_zero(),
                                two_or(b, b.var("h"), b.var("s")),
                            ],
                        );
                        let bp = b.lam("a", p, |b| {
                            let mp = b.lam("_", p, |_| shr);
                            let p1 = b.apps(
                                b.var("ih"),
                                &[
                                    b.c0(bin.bin_zero),
                                    b.two_one(),
                                    two_or(b, b.var("h"), b.var("s")),
                                ],
                            );
                            b.apps(
                                prec,
                                &[
                                    mp,
                                    p1,
                                    p_step(b, b.two_zero()),
                                    p_step(b, b.two_one()),
                                    b.var("a"),
                                ],
                            )
                        });
                        let bn = b.lam("_a", p, |b| {
                            b.apps(
                                b.c0(shr_mk),
                                &[b.c0(bin.bin_zero), b.two_zero(), b.two_one()],
                            )
                        });
                        b.apps(brec, &[mb, b0, bp, bn, b.var("q")])
                    },
                );
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // 9. ieee_decode : IeeeFormat -> BinPos -> DecodedFin
    //    Decodes a nonzero finite magnitude `mag` in format `fmt` into `sig * 2^exp`.
    let ieee_decode = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(fmt_ty), b.arrow(b.c0(bin.bin_pos), b.c0(dec_ty))),
        |b| {
            let ft = b.c0(fmt_ty);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(basic.split_bits_ty);
            let bl = b.c0(basic.bit_list);
            let dt = b.c0(dec_ty);
            let frec = b.c_level(fmt_rec, 0);
            let srec = b.c_level(basic.split_bits_rec, 0);
            let decode_fmt = |b: &Builder<'_>, frac_bits: u32, emin_abs: u128, bias_pm1: u128| {
                let c_fb = count_lit(b, basic.count_z, basic.count_s, frac_bits);
                let emin = bi_lit(b, bin, true, emin_abs);
                let bias = bi_lit(b, bin, false, bias_pm1);
                let ms = b.lam("_", sb, |_| dt);
                let br_s = b.lam("q", p, |b| b.app2(dec_mk, b.var("q"), emin));
                let br_f = b.lam("eb", p, |b| {
                    b.lam("frac", bl, |b| {
                        let sig = b.app2(basic.prepend_bits, b.var("frac"), b.c0(bin.pos_one));
                        let exp =
                            b.app2(arith.bin_sub, b.app1(bin.bin_pos_ctor, b.var("eb")), bias);
                        b.app2(dec_mk, sig, exp)
                    })
                });
                b.apps(
                    srec,
                    &[ms, br_s, br_f, b.app2(basic.split_bits, c_fb, b.var("mag"))],
                )
            };
            b.lam("fmt", ft, |b| {
                b.lam("mag", p, |b| {
                    let mf = b.lam("_", ft, |_| dt);
                    b.apps(
                        frec,
                        &[
                            mf,
                            decode_fmt(b, 23, 149, 150),
                            decode_fmt(b, 52, 1074, 1075),
                            b.var("fmt"),
                        ],
                    )
                })
            })
        },
    )?;

    // 10. dir_round_up : IeeeRoundDir -> Two -> Two -> Two -> Two -> Two
    //     (dir, neg, q_odd, half, sticky) -> whether to increment magnitude.
    let dir_round_up = push_def(
        arena,
        declarations,
        |b| {
            let dt = b.c0(dir_ty);
            let two = b.two();
            b.arrow(
                dt,
                b.arrow(two, b.arrow(two, b.arrow(two, b.arrow(two, two)))),
            )
        },
        |b| {
            let dt = b.c0(dir_ty);
            let two = b.two();
            let drec = b.c_level(dir_rec, 0);
            b.lam("dir", dt, |b| {
                b.lam("neg", two, |b| {
                    b.lam("q_odd", two, |b| {
                        b.lam("half", two, |b| {
                            b.lam("sticky", two, |b| {
                                let md = b.lam("_", dt, |_| two);
                                let inexact = two_or(b, b.var("half"), b.var("sticky"));
                                let rne = two_and(
                                    b,
                                    b.var("half"),
                                    two_or(b, b.var("sticky"), b.var("q_odd")),
                                );
                                let rtz = b.two_zero();
                                let rtp = two_and(b, two_not(b, b.var("neg")), inexact);
                                let rtn = two_and(b, b.var("neg"), inexact);
                                b.apps(drec, &[md, rne, rtz, rtp, rtn, b.var("dir")])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 11. dir_overflow : IeeeRoundDir -> Two -> BinPos -> IeeeMeaning
    //     Returns ±Inf or ±max_fin_mag according to IEEE-754 rounding direction.
    let dir_overflow = push_def(
        arena,
        declarations,
        |b| {
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(dt, b.arrow(two, b.arrow(p, m)))
        },
        |b| {
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let m = b.c0(ieee.ieee_meaning);
            let drec = b.c_level(dir_rec, 0);
            b.lam("dir", dt, |b| {
                b.lam("neg", two, |b| {
                    b.lam("max_mag", p, |b| {
                        let md = b.lam("_", dt, |_| m);
                        let cm = b.lam("_", two, |_| m);
                        let signed_inf = b.case_two(
                            cm,
                            b.c0(ieee.ieee_pos_inf),
                            b.c0(ieee.ieee_neg_inf),
                            b.var("neg"),
                        );
                        let signed_max = b.case_two(
                            cm,
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("max_mag"))),
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("max_mag"))),
                            b.var("neg"),
                        );
                        let rtp = b.case_two(
                            cm,
                            b.c0(ieee.ieee_pos_inf),
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("max_mag"))),
                            b.var("neg"),
                        );
                        let rtn = b.case_two(
                            cm,
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("max_mag"))),
                            b.c0(ieee.ieee_neg_inf),
                            b.var("neg"),
                        );
                        b.apps(drec, &[md, signed_inf, signed_max, rtp, rtn, b.var("dir")])
                    })
                })
            })
        },
    )?;

    // 11b. Single-pass significand scanner:
    //      Inductive ScanState := MkScan Count BinPos Two Two BinInt
    //        (rem_bits_to_fill, top_q, half_bit, sticky_bit, dropped_count)
    //      Visits `sig : BinPos` EXACTLY ONCE from MSB to LSB via `pos_rec`!
    let count_t = arena.insert(Term::Constant {
        declaration: basic.count,
        levels: Vec::new(),
    });
    let scan_ty = push_inductive(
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
    let (scan_mk, scan_rec) = (scan_ty + 1, scan_ty + 2);

    let count_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(basic.count), b.c0(bin.bin_int)),
        |b| {
            let ct = b.c0(basic.count);
            let bi = b.c0(bin.bin_int);
            let crec = b.c_level(basic.count_rec, 0);
            b.lam("c", ct, |b| {
                let m = b.lam("_", ct, |_| bi);
                let cs = b.lam("_k", ct, |b| {
                    b.lam("ih", bi, |b| b.app1(arith.bin_succ, b.var("ih")))
                });
                b.apps(crec, &[m, b.c0(bin.bin_zero), cs, b.var("c")])
            })
        },
    )?;

    // scan_sig : Count -> BinPos -> ScanState
    //   `scan_sig (p - 1) sig` extracts top `p` bits, half bit, sticky bit, and dropped bit count
    //   in ONE single pass over `sig` (zero call-by-name duplication of `sig`!).
    let scan_sig = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(basic.count), b.arrow(b.c0(bin.bin_pos), b.c0(scan_ty))),
        |b| {
            let ct = b.c0(basic.count);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let sc = b.c0(scan_ty);
            let prec = b.c_level(bin.pos_rec, 0);
            let screc = b.c_level(scan_rec, 0);
            let crec = b.c_level(basic.count_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let step_rem_zero = |b: &Builder<'_>, is_one: bool| {
                let mb = b.lam("_", bi, |_| sc);
                let d_z = b.apps(
                    b.c0(scan_mk),
                    &[
                        b.c0(basic.count_z),
                        b.var("q"),
                        if is_one { b.two_one() } else { b.two_zero() },
                        b.two_zero(),
                        b.app1(bin.bin_pos_ctor, b.c0(bin.pos_one)),
                    ],
                );
                let d_p = b.lam("d", p, |b| {
                    b.apps(
                        b.c0(scan_mk),
                        &[
                            b.c0(basic.count_z),
                            b.var("q"),
                            b.var("h"),
                            if is_one { b.two_one() } else { b.var("s") },
                            b.app1(bin.bin_pos_ctor, b.app1(arith.pos_succ, b.var("d"))),
                        ],
                    )
                });
                let d_n = b.lam("_", p, |b| {
                    b.apps(
                        b.c0(scan_mk),
                        &[
                            b.c0(basic.count_z),
                            b.var("q"),
                            b.var("h"),
                            b.var("s"),
                            b.var("dr"),
                        ],
                    )
                });
                b.apps(brec, &[mb, d_z, d_p, d_n, b.var("dr")])
            };
            let step_rem_succ = |b: &Builder<'_>, is_one: bool| {
                bind_lams(b, &[("k", ct), ("_ihc", sc)], |b| {
                    let ctor = if is_one { bin.pos_x1 } else { bin.pos_x0 };
                    let next_q = b.app1(ctor, b.var("q"));
                    b.apps(
                        b.c0(scan_mk),
                        &[
                            b.var("k"),
                            next_q,
                            b.two_zero(),
                            b.two_zero(),
                            b.c0(bin.bin_zero),
                        ],
                    )
                })
            };
            let step = |b: &Builder<'_>, is_one: bool| {
                bind_lams(b, &[("_r", p), ("ih", sc)], |b| {
                    let msc = b.lam("_", sc, |_| sc);
                    let br = bind_lams(
                        b,
                        &[("rem", ct), ("q", p), ("h", two), ("s", two), ("dr", bi)],
                        |b| {
                            let mc = b.lam("_", ct, |_| sc);
                            let c_z = step_rem_zero(b, is_one);
                            let c_s = step_rem_succ(b, is_one);
                            b.apps(crec, &[mc, c_z, c_s, b.var("rem")])
                        },
                    );
                    b.apps(screc, &[msc, br, b.var("ih")])
                })
            };
            bind_lams(b, &[("pm1", ct), ("sig", p)], |b| {
                let mp = b.lam("_", p, |_| sc);
                let base = b.apps(
                    b.c0(scan_mk),
                    &[
                        b.var("pm1"),
                        b.c0(bin.pos_one),
                        b.two_zero(),
                        b.two_zero(),
                        b.c0(bin.bin_zero),
                    ],
                );
                b.apps(
                    prec,
                    &[mp, base, step(b, false), step(b, true), b.var("sig")],
                )
            })
        },
    )?;

    // 12. ieee_round_dyadic_fmt : (per-format helper)
    //     Round `(-1)^neg * (sig + eps) * 2^exp` in ONE single pass over `sig`.
    let round_dyadic_for = |b: &Builder<'_>,
                            p_bits: u128,
                            frac_bits: u32,
                            emin_sub_abs: u128,
                            emax_unbiased: u128,
                            bias_pm1: u128,
                            max_fin_mag: u128| {
        let p = b.c0(bin.bin_pos);
        let bi = b.c0(bin.bin_int);
        let ct = b.c0(basic.count);
        let two = b.two();
        let m = b.c0(ieee.ieee_meaning);
        let shr = b.c0(shr_ty);
        let sc = b.c0(scan_ty);
        let sb = b.c0(basic.split_bits_ty);
        let bl_ty = b.c0(basic.bit_list);
        let brec = b.c_level(bin.bin_int_rec, 0);
        let prec = b.c_level(bin.pos_rec, 0);
        let shrec = b.c_level(shr_rec, 0);
        let screc = b.c_level(scan_rec, 0);
        let crec = b.c_level(basic.count_rec, 0);
        let srec = b.c_level(basic.split_bits_rec, 0);

        let p_pos = pos_lit(b, bin, p_bits);
        let emin = bi_lit(b, bin, true, emin_sub_abs);
        let emax = bi_lit(b, bin, false, emax_unbiased);
        let bias = bi_lit(b, bin, false, bias_pm1);
        let two_p = pos_lit(b, bin, 1u128 << p_bits);
        let two_pm1 = pos_lit(b, bin, 1u128 << (p_bits - 1));
        let max_mag = pos_lit(b, bin, max_fin_mag);
        let c_fb = count_lit(b, basic.count_z, basic.count_s, frac_bits);

        // Emit an already-normalized `(qf, ef)` (with `qf < 2^p`).
        let emit_in_range_or_ov = |b: &Builder<'_>, qf: TermHandle, ef: TermHandle| {
            let ov = b.app2(bin.bin_lt, emax, ef);
            let ov_res = b.apps(b.c0(dir_overflow), &[b.var("dir"), b.var("neg"), max_mag]);
            let in_range = {
                let is_sub = b.app2(bin.pos_lt, qf, two_pm1);
                let norm_mag = {
                    let biased = b.app2(arith.bin_add, ef, bias);
                    let mb2 = b.lam("_", bi, |_| p);
                    let bp2 = b.lam("be", p, |b| {
                        let ms = b.lam("_", sb, |_| p);
                        let qf1 = b.shift(qf, 0, 1);
                        b.apps(
                            srec,
                            &[
                                ms,
                                b.lam("x", p, |b| b.var("x")),
                                b.lam("_h", p, |b| {
                                    b.lam("fr", bl_ty, |b| {
                                        b.app2(basic.prepend_bits, b.var("fr"), b.var("be"))
                                    })
                                }),
                                b.app2(basic.split_bits, c_fb, qf1),
                            ],
                        )
                    });
                    b.apps(
                        brec,
                        &[mb2, qf, bp2, b.lam("_", p, |b| b.shift(qf, 0, 1)), biased],
                    )
                };
                let mag = b.case_two(b.lam("_", two, |_| p), norm_mag, qf, is_sub);
                let signed_fin = b.lam("mag_", p, |b| {
                    let cm = b.lam("_", two, |_| m);
                    b.case_two(
                        cm,
                        b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("mag_"))),
                        b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("mag_"))),
                        b.var("neg"),
                    )
                });
                b.apps(signed_fin, &[mag])
            };
            let cm = b.lam("_", two, |_| m);
            b.case_two(cm, in_range, ov_res, ov)
        };

        // Round `(q_opt, half, sticky)` at `target_exp`.
        let finalize_pos = |b: &Builder<'_>,
                            q: TermHandle,
                            target_exp: TermHandle,
                            half: TermHandle,
                            sticky: TermHandle| {
            let q_odd = b.apps(
                prec,
                &[
                    b.lam("_", p, |_| two),
                    b.two_one(),
                    b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                    b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                    q,
                ],
            );
            let rup = b.apps(
                b.c0(dir_round_up),
                &[b.var("dir"), b.var("neg"), q_odd, half, sticky],
            );
            let br_no = emit_in_range_or_ov(b, q, target_exp);
            let br_up = {
                let q1_lam = b.lam("q1", p, |b| {
                    let te1 = b.shift(target_exp, 0, 1);
                    let carry = b.app2(bin.pos_eq, b.var("q1"), two_p);
                    let cm = b.lam("_", two, |_| m);
                    b.case_two(
                        cm,
                        emit_in_range_or_ov(b, b.var("q1"), te1),
                        emit_in_range_or_ov(b, two_pm1, b.app1(arith.bin_succ, te1)),
                        carry,
                    )
                });
                b.apps(q1_lam, &[b.app1(arith.pos_succ, q)])
            };
            let cm = b.lam("_", two, |_| m);
            b.case_two(cm, br_no, br_up, rup)
        };

        let msc = b.lam("_", sc, |_| m);
        let br_scan = b.lam("rem", ct, |b| {
            b.lam("q", p, |b| {
                b.lam("h", two, |b| {
                    b.lam("s", two, |b| {
                        b.lam("dr", bi, |b| {
                            // exp_q = exp + dr
                            let exp_q = b.app2(arith.bin_add, b.var("exp"), b.var("dr"));
                            let diff = b.app2(arith.bin_sub, exp_q, emin);
                            let mb = b.lam("_", bi, |_| m);
                            // exp_q == emin:
                            let d_zero = finalize_pos(
                                b,
                                b.var("q"),
                                emin,
                                b.var("h"),
                                two_or(b, b.var("s"), b.var("in_sticky")),
                            );
                            // exp_q > emin (avail = exp_q - emin > 0):
                            let d_pos = b.lam("avail", p, |b| {
                                let exp_q_1 = b.app2(arith.bin_add, b.var("exp"), b.var("dr"));
                                let mc = b.lam("_", ct, |_| m);
                                let rem_z = finalize_pos(
                                    b,
                                    b.var("q"),
                                    exp_q_1,
                                    b.var("h"),
                                    two_or(b, b.var("s"), b.var("in_sticky")),
                                );
                                let rem_s = b.lam("_k", ct, |b| {
                                    b.lam("_ihc", m, |b| {
                                        let rem_bi = b.app1(count_to_bin, b.var("rem"));
                                        let avail_bi = b.app1(bin.bin_pos_ctor, b.var("avail"));
                                        let exp_q_2 =
                                            b.app2(arith.bin_add, b.var("exp"), b.var("dr"));
                                        let cm = b.lam("_", two, |_| m);
                                        let use_avail = finalize_pos(
                                            b,
                                            b.app2(
                                                basic.prepend_zeros,
                                                b.app1(pos_to_count, b.var("avail")),
                                                b.var("q"),
                                            ),
                                            emin,
                                            b.var("h"),
                                            two_or(b, b.var("s"), b.var("in_sticky")),
                                        );
                                        let use_rem = finalize_pos(
                                            b,
                                            b.app2(basic.prepend_zeros, b.var("rem"), b.var("q")),
                                            b.app2(arith.bin_sub, exp_q_2, rem_bi),
                                            b.var("h"),
                                            two_or(b, b.var("s"), b.var("in_sticky")),
                                        );
                                        b.case_two(
                                            cm,
                                            use_rem,
                                            use_avail,
                                            b.app2(bin.bin_lt, avail_bi, rem_bi),
                                        )
                                    })
                                });
                                b.apps(crec, &[mc, rem_z, rem_s, b.var("rem")])
                            });
                            // exp_q < emin (subnormal right shift by rsh = emin - exp_q > 0):
                            let d_neg = b.lam("rsh", p, |b| {
                                let too_far = b.app2(bin.pos_lt, p_pos, b.var("rsh"));
                                let ms = b.lam("_", two, |_| shr);
                                let far = b.apps(
                                    b.c0(shr_mk),
                                    &[b.c0(bin.bin_zero), b.two_zero(), b.two_one()],
                                );
                                let near = b.apps(
                                    b.c0(shr_loop),
                                    &[
                                        b.app1(pos_to_count, b.var("rsh")),
                                        b.app1(bin.bin_pos_ctor, b.var("q")),
                                        b.two_zero(),
                                        two_or(
                                            b,
                                            b.var("h"),
                                            two_or(b, b.var("s"), b.var("in_sticky")),
                                        ),
                                    ],
                                );
                                let shr_res = b.case_two(ms, near, far, too_far);
                                let msh = b.lam("_", shr, |_| m);
                                let finish_sub = b.lam("q_opt", bi, |b| {
                                    b.lam("half", two, |b| {
                                        b.lam("sticky", two, |b| {
                                            let cm = b.lam("_", two, |_| m);
                                            let signed_zero = b.case_two(
                                                cm,
                                                b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                                                b.c0(ieee.ieee_neg_zero),
                                                b.var("neg"),
                                            );
                                            let min_sub = b.case_two(
                                                cm,
                                                b.app1(
                                                    ieee.ieee_finite,
                                                    b.app1(bin.bin_pos_ctor, b.c0(bin.pos_one)),
                                                ),
                                                b.app1(
                                                    ieee.ieee_finite,
                                                    b.app1(bin.bin_neg_ctor, b.c0(bin.pos_one)),
                                                ),
                                                b.var("neg"),
                                            );
                                            let mb2 = b.lam("_", bi, |_| m);
                                            let b_z = {
                                                let rup = b.apps(
                                                    b.c0(dir_round_up),
                                                    &[
                                                        b.var("dir"),
                                                        b.var("neg"),
                                                        b.two_zero(),
                                                        b.var("half"),
                                                        b.var("sticky"),
                                                    ],
                                                );
                                                b.case_two(cm, signed_zero, min_sub, rup)
                                            };
                                            let b_p = b.lam("qs", p, |b| {
                                                finalize_pos(
                                                    b,
                                                    b.var("qs"),
                                                    emin,
                                                    b.var("half"),
                                                    b.var("sticky"),
                                                )
                                            });
                                            let b_n = b.lam("_", p, |b| b.c0(ieee.ieee_nan));
                                            b.apps(brec, &[mb2, b_z, b_p, b_n, b.var("q_opt")])
                                        })
                                    })
                                });
                                b.apps(shrec, &[msh, finish_sub, shr_res])
                            });
                            b.apps(brec, &[mb, d_zero, d_pos, d_neg, diff])
                        })
                    })
                })
            })
        });
        b.apps(screc, &[msc, br_scan, b.app2(scan_sig, c_fb, b.var("sig"))])
    };

    let ieee_round_dyadic = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(
                ft,
                b.arrow(dt, b.arrow(two, b.arrow(p, b.arrow(bi, b.arrow(two, m))))),
            )
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            let frec = b.c_level(fmt_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("neg", two, |b| {
                        b.lam("sig", p, |b| {
                            b.lam("exp", bi, |b| {
                                b.lam("in_sticky", two, |b| {
                                    let mf = b.lam("_", ft, |_| m);
                                    b.apps(
                                        frec,
                                        &[
                                            mf,
                                            round_dyadic_for(b, 24, 23, 149, 104, 150, 0x7f7f_ffff),
                                            round_dyadic_for(
                                                b,
                                                53,
                                                52,
                                                1074,
                                                971,
                                                1075,
                                                0x7fef_ffff_ffff_ffff,
                                            ),
                                            b.var("fmt"),
                                        ],
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 13. cancel_zero : IeeeRoundDir -> IeeeMeaning
    //     Opposite-sign exact cancellation yields `-0.0` iff `dir == DirRTN`, else `+0.0`.
    let cancel_zero = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(dir_ty), b.c0(ieee.ieee_meaning)),
        |b| {
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            let drec = b.c_level(dir_rec, 0);
            let pz = b.app1(ieee.ieee_finite, b.c0(bin.bin_zero));
            b.lam("dir", dt, |b| {
                let md = b.lam("_", dt, |_| m);
                b.apps(
                    drec,
                    &[md, pz, pz, pz, b.c0(ieee.ieee_neg_zero), b.var("dir")],
                )
            })
        },
    )?;

    // 14. add_dyadic_ordered :
    //     (fmt, dir, neg1, sig1, exp1, neg2, sig2, exp2) -> IeeeMeaning
    //     Assumes `exp1 >= exp2`!
    let add_dyadic_ordered = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(
                ft,
                b.arrow(
                    dt,
                    b.arrow(
                        two,
                        b.arrow(p, b.arrow(bi, b.arrow(two, b.arrow(p, b.arrow(bi, m))))),
                    ),
                ),
            )
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            let frec = b.c_level(fmt_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("neg1", two, |b| {
                        b.lam("sig1", p, |b| {
                            b.lam("exp1", bi, |b| {
                                b.lam("neg2", two, |b| {
                                    b.lam("sig2", p, |b| {
                                        b.lam("exp2", bi, |b| {
                                            let combine_exact =
                                                |b: &Builder<'_>, s1: TermHandle| {
                                                    let same = two_not(
                                                        b,
                                                        two_xor(b, b.var("neg1"), b.var("neg2")),
                                                    );
                                                    let cm = b.lam("_", two, |_| m);
                                                    let br_same = b.apps(
                                                        b.c0(ieee_round_dyadic),
                                                        &[
                                                            b.var("fmt"),
                                                            b.var("dir"),
                                                            b.var("neg1"),
                                                            b.app2(
                                                                arith.pos_add,
                                                                s1,
                                                                b.var("sig2"),
                                                            ),
                                                            b.var("exp2"),
                                                            b.two_zero(),
                                                        ],
                                                    );
                                                    let br_opp = {
                                                        let diff = b.app2(
                                                            arith.pos_sub_int,
                                                            s1,
                                                            b.var("sig2"),
                                                        );
                                                        let mb = b.lam("_", bi, |_| m);
                                                        let b0 = b.app1(cancel_zero, b.var("dir"));
                                                        let bp = b.lam("r", p, |b| {
                                                            b.apps(
                                                                b.c0(ieee_round_dyadic),
                                                                &[
                                                                    b.var("fmt"),
                                                                    b.var("dir"),
                                                                    b.var("neg1"),
                                                                    b.var("r"),
                                                                    b.var("exp2"),
                                                                    b.two_zero(),
                                                                ],
                                                            )
                                                        });
                                                        let bn = b.lam("r", p, |b| {
                                                            b.apps(
                                                                b.c0(ieee_round_dyadic),
                                                                &[
                                                                    b.var("fmt"),
                                                                    b.var("dir"),
                                                                    b.var("neg2"),
                                                                    b.var("r"),
                                                                    b.var("exp2"),
                                                                    b.two_zero(),
                                                                ],
                                                            )
                                                        });
                                                        b.apps(brec, &[mb, b0, bp, bn, diff])
                                                    };
                                                    b.case_two(cm, br_opp, br_same, same)
                                                };
                                            let diff_exp =
                                                b.app2(arith.bin_sub, b.var("exp1"), b.var("exp2"));
                                            let mb = b.lam("_", bi, |_| m);
                                            let d_zero = combine_exact(b, b.var("sig1"));
                                            let d_pos = b.lam("d", p, |b| {
                                                let pad_p = b.apps(
                                                    frec,
                                                    &[
                                                        b.lam("_", ft, |_| p),
                                                        pos_lit(b, bin, 27),
                                                        pos_lit(b, bin, 56),
                                                        b.var("fmt"),
                                                    ],
                                                );
                                                let max_d = b.app2(
                                                    arith.pos_add,
                                                    b.app1(pos_bit_len, b.var("sig2")),
                                                    pad_p,
                                                );
                                                let is_far = b.app2(bin.pos_lt, max_d, b.var("d"));
                                                let br_near = combine_exact(
                                                    b,
                                                    b.app2(
                                                        basic.prepend_zeros,
                                                        b.app1(pos_to_count, b.var("d")),
                                                        b.var("sig1"),
                                                    ),
                                                );
                                                let br_far = {
                                                    let pad_ct = b.apps(
                                                        frec,
                                                        &[
                                                            b.lam("_", ft, |_| b.c0(basic.count)),
                                                            count_lit(
                                                                b,
                                                                basic.count_z,
                                                                basic.count_s,
                                                                27,
                                                            ),
                                                            count_lit(
                                                                b,
                                                                basic.count_z,
                                                                basic.count_s,
                                                                56,
                                                            ),
                                                            b.var("fmt"),
                                                        ],
                                                    );
                                                    let pad_bi = b.apps(
                                                        frec,
                                                        &[
                                                            b.lam("_", ft, |_| bi),
                                                            bi_lit(b, bin, false, 27),
                                                            bi_lit(b, bin, false, 56),
                                                            b.var("fmt"),
                                                        ],
                                                    );
                                                    let s1_hi = b.app2(
                                                        basic.prepend_zeros,
                                                        pad_ct,
                                                        b.var("sig1"),
                                                    );
                                                    let e_grid = b.app2(
                                                        arith.bin_sub,
                                                        b.var("exp1"),
                                                        pad_bi,
                                                    );
                                                    let same = two_not(
                                                        b,
                                                        two_xor(b, b.var("neg1"), b.var("neg2")),
                                                    );
                                                    let s1_adj = b.case_two(
                                                        b.lam("_", two, |_| p),
                                                        {
                                                            // s1_hi - 1 (>= 2^27 - 1 > 0)
                                                            let pred =
                                                                b.app1(arith.pos_pred_int, s1_hi);
                                                            b.apps(
                                                                brec,
                                                                &[
                                                                    b.lam("_", bi, |_| p),
                                                                    b.c0(bin.pos_one),
                                                                    b.lam("r", p, |b| b.var("r")),
                                                                    b.lam("_", p, |b| {
                                                                        b.c0(bin.pos_one)
                                                                    }),
                                                                    pred,
                                                                ],
                                                            )
                                                        },
                                                        s1_hi,
                                                        same,
                                                    );
                                                    b.apps(
                                                        b.c0(ieee_round_dyadic),
                                                        &[
                                                            b.var("fmt"),
                                                            b.var("dir"),
                                                            b.var("neg1"),
                                                            s1_adj,
                                                            e_grid,
                                                            b.two_one(),
                                                        ],
                                                    )
                                                };
                                                let cm = b.lam("_", two, |_| m);
                                                b.case_two(cm, br_near, br_far, is_far)
                                            });
                                            let d_neg = b.lam("_", p, |b| b.c0(ieee.ieee_nan));
                                            b.apps(brec, &[mb, d_zero, d_pos, d_neg, diff_exp])
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 15. add_dyadic : swaps if `exp1 < exp2`, then calls `add_dyadic_ordered`.
    let add_dyadic = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(
                ft,
                b.arrow(
                    dt,
                    b.arrow(
                        two,
                        b.arrow(p, b.arrow(bi, b.arrow(two, b.arrow(p, b.arrow(bi, m))))),
                    ),
                ),
            )
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("neg1", two, |b| {
                        b.lam("sig1", p, |b| {
                            b.lam("exp1", bi, |b| {
                                b.lam("neg2", two, |b| {
                                    b.lam("sig2", p, |b| {
                                        b.lam("exp2", bi, |b| {
                                            let cm = b.lam("_", two, |_| m);
                                            let no_swap = b.apps(
                                                b.c0(add_dyadic_ordered),
                                                &[
                                                    b.var("fmt"),
                                                    b.var("dir"),
                                                    b.var("neg1"),
                                                    b.var("sig1"),
                                                    b.var("exp1"),
                                                    b.var("neg2"),
                                                    b.var("sig2"),
                                                    b.var("exp2"),
                                                ],
                                            );
                                            let swap = b.apps(
                                                b.c0(add_dyadic_ordered),
                                                &[
                                                    b.var("fmt"),
                                                    b.var("dir"),
                                                    b.var("neg2"),
                                                    b.var("sig2"),
                                                    b.var("exp2"),
                                                    b.var("neg1"),
                                                    b.var("sig1"),
                                                    b.var("exp1"),
                                                ],
                                            );
                                            b.case_two(
                                                cm,
                                                no_swap,
                                                swap,
                                                b.app2(bin.bin_lt, b.var("exp1"), b.var("exp2")),
                                            )
                                        })
                                    })
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 16. ieee_add_ep : IeeeFormat -> IeeeRoundDir -> ExactProd -> IeeeMeaning -> IeeeMeaning
    //     Unified exact-dyadic/special addition `ep + c` used by BOTH `ieee_add` AND `ieee_fma`!
    let ieee_add_ep = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let ep = b.c0(ep_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(ep, b.arrow(m, m))))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let ep = b.c0(ep_ty);
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let dec = b.c0(dec_ty);
            let two = b.two();
            let eprec = b.c_level(ep_rec, 0);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let drec = b.c_level(dec_rec, 0);
            let build_c_inf = |b: &Builder<'_>| {
                b.lam("np", two, |b| {
                    let mi = b.lam("_", m, |_| m);
                    let cm = b.lam("_", two, |_| m);
                    let same_inf = b.case_two(
                        cm,
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_neg_inf),
                        b.var("np"),
                    );
                    let r_ninf = b.case_two(
                        cm,
                        b.c0(ieee.ieee_nan),
                        b.c0(ieee.ieee_neg_inf),
                        b.var("np"),
                    );
                    let r_pinf = b.case_two(
                        cm,
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_nan),
                        b.var("np"),
                    );
                    let r_fin = b.lam("_q", bi, |b| {
                        let cm = b.lam("_", two, |_| m);
                        b.case_two(
                            cm,
                            b.c0(ieee.ieee_pos_inf),
                            b.c0(ieee.ieee_neg_inf),
                            b.var("np"),
                        )
                    });
                    b.apps(
                        irec,
                        &[
                            mi,
                            b.c0(ieee.ieee_nan),
                            r_ninf,
                            r_pinf,
                            same_inf,
                            r_fin,
                            b.var("rhs"),
                        ],
                    )
                })
            };
            let build_c_zero = |b: &Builder<'_>| {
                b.lam("np", two, |b| {
                    let mi = b.lam("_", m, |_| m);
                    let cm = b.lam("_", two, |_| m);
                    let r_nz = b.case_two(
                        cm,
                        b.app1(cancel_zero, b.var("dir")),
                        b.c0(ieee.ieee_neg_zero),
                        b.var("np"),
                    );
                    let r_fin = b.lam("q", bi, |b| {
                        let mb = b.lam("_", bi, |_| m);
                        let cm = b.lam("_", two, |_| m);
                        let pz = b.app1(ieee.ieee_finite, b.c0(bin.bin_zero));
                        let q_z =
                            b.case_two(cm, pz, b.app1(cancel_zero, b.var("dir")), b.var("np"));
                        let q_p = b.lam("a", p, |b| {
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("a")))
                        });
                        let q_n = b.lam("a", p, |b| {
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("a")))
                        });
                        b.apps(brec, &[mb, q_z, q_p, q_n, b.var("q")])
                    });
                    b.apps(
                        irec,
                        &[
                            mi,
                            b.c0(ieee.ieee_nan),
                            b.c0(ieee.ieee_neg_inf),
                            b.c0(ieee.ieee_pos_inf),
                            r_nz,
                            r_fin,
                            b.var("rhs"),
                        ],
                    )
                })
            };
            let build_add_mag = |b: &Builder<'_>, r_neg: TermHandle| {
                b.lam("a", p, |b| {
                    let md = b.lam("_", dec, |_| m);
                    let br = bind_lams(b, &[("sr", p), ("er", bi)], |b| {
                        b.apps(
                            b.c0(add_dyadic),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("np"),
                                b.var("sp"),
                                b.var("ep_"),
                                r_neg,
                                b.var("sr"),
                                b.var("er"),
                            ],
                        )
                    });
                    b.apps(
                        drec,
                        &[md, br, b.app2(ieee_decode, b.var("fmt"), b.var("a"))],
                    )
                })
            };
            let build_c_fin = |b: &Builder<'_>| {
                bind_lams(b, &[("np", two), ("sp", p), ("ep_", bi)], |b| {
                    let round_lhs = b.apps(
                        b.c0(ieee_round_dyadic),
                        &[
                            b.var("fmt"),
                            b.var("dir"),
                            b.var("np"),
                            b.var("sp"),
                            b.var("ep_"),
                            b.two_zero(),
                        ],
                    );
                    let mi = b.lam("_", m, |_| m);
                    let r_fin = b.lam("q", bi, |b| {
                        let mb = b.lam("_", bi, |_| m);
                        let q_z = b.apps(
                            b.c0(ieee_round_dyadic),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("np"),
                                b.var("sp"),
                                b.var("ep_"),
                                b.two_zero(),
                            ],
                        );
                        b.apps(
                            brec,
                            &[
                                mb,
                                q_z,
                                build_add_mag(b, b.two_zero()),
                                build_add_mag(b, b.two_one()),
                                b.var("q"),
                            ],
                        )
                    });
                    b.apps(
                        irec,
                        &[
                            mi,
                            b.c0(ieee.ieee_nan),
                            b.c0(ieee.ieee_neg_inf),
                            b.c0(ieee.ieee_pos_inf),
                            round_lhs,
                            r_fin,
                            b.var("rhs"),
                        ],
                    )
                })
            };
            bind_lams(
                b,
                &[("fmt", ft), ("dir", dt), ("lhs", ep), ("rhs", m)],
                |b| {
                    let mep = b.lam("_", ep, |_| m);
                    b.apps(
                        eprec,
                        &[
                            mep,
                            b.c0(ieee.ieee_nan),
                            build_c_inf(b),
                            build_c_zero(b),
                            build_c_fin(b),
                            b.var("lhs"),
                        ],
                    )
                },
            )
        },
    )?;

    // 17. meaning_to_ep : IeeeFormat -> IeeeMeaning -> ExactProd
    let meaning_to_ep = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(fmt_ty), b.arrow(b.c0(ieee.ieee_meaning), b.c0(ep_ty))),
        |b| {
            let ft = b.c0(fmt_ty);
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let dec = b.c0(dec_ty);
            let ep = b.c0(ep_ty);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let drec = b.c_level(dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("x", m, |b| {
                    let mi = b.lam("_", m, |_| ep);
                    let c_fin = b.lam("q", bi, |b| {
                        let mb = b.lam("_", bi, |_| ep);
                        let mk = |b: &Builder<'_>, neg: TermHandle| {
                            b.lam("a", p, |b| {
                                let md = b.lam("_", dec, |_| ep);
                                let br = b.lam("s", p, |b| {
                                    b.lam("e", bi, |b| {
                                        b.apps(b.c0(ep_fin), &[neg, b.var("s"), b.var("e")])
                                    })
                                });
                                b.apps(
                                    drec,
                                    &[md, br, b.app2(ieee_decode, b.var("fmt"), b.var("a"))],
                                )
                            })
                        };
                        b.apps(
                            brec,
                            &[
                                mb,
                                b.app1(ep_zero, b.two_zero()),
                                mk(b, b.two_zero()),
                                mk(b, b.two_one()),
                                b.var("q"),
                            ],
                        )
                    });
                    b.apps(
                        irec,
                        &[
                            mi,
                            b.c0(ep_nan),
                            b.app1(ep_inf, b.two_one()),
                            b.app1(ep_inf, b.two_zero()),
                            b.app1(ep_zero, b.two_one()),
                            c_fin,
                            b.var("x"),
                        ],
                    )
                })
            })
        },
    )?;

    // 18. exact_mul_ep : IeeeFormat -> IeeeMeaning -> IeeeMeaning -> ExactProd
    let exact_mul_ep = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let m = b.c0(ieee.ieee_meaning);
            let ep = b.c0(ep_ty);
            b.arrow(ft, b.arrow(m, b.arrow(m, ep)))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let m = b.c0(ieee.ieee_meaning);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let ep = b.c0(ep_ty);
            let eprec = b.c_level(ep_rec, 0);
            let build_a_inf = |b: &Builder<'_>, mep: TermHandle| {
                b.lam("na", two, |b| {
                    let b_inf = b.lam("nb", two, |b| {
                        b.app1(ep_inf, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    let b_zero = b.lam("_nb", two, |b| b.c0(ep_nan));
                    let b_fin = bind_lams(b, &[("nb", two), ("_sb", p), ("_eb", bi)], |b| {
                        b.app1(ep_inf, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    b.apps(
                        eprec,
                        &[mep, b.c0(ep_nan), b_inf, b_zero, b_fin, b.var("lb")],
                    )
                })
            };
            let build_a_zero = |b: &Builder<'_>, mep: TermHandle| {
                b.lam("na", two, |b| {
                    let b_inf = b.lam("_nb", two, |b| b.c0(ep_nan));
                    let b_zero = b.lam("nb", two, |b| {
                        b.app1(ep_zero, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    let b_fin = bind_lams(b, &[("nb", two), ("_sb", p), ("_eb", bi)], |b| {
                        b.app1(ep_zero, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    b.apps(
                        eprec,
                        &[mep, b.c0(ep_nan), b_inf, b_zero, b_fin, b.var("lb")],
                    )
                })
            };
            let build_a_fin = |b: &Builder<'_>, mep: TermHandle| {
                bind_lams(b, &[("na", two), ("sa", p), ("ea_", bi)], |b| {
                    let b_inf = b.lam("nb", two, |b| {
                        b.app1(ep_inf, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    let b_zero = b.lam("nb", two, |b| {
                        b.app1(ep_zero, two_xor(b, b.var("na"), b.var("nb")))
                    });
                    let b_fin = bind_lams(b, &[("nb", two), ("sb", p), ("eb_", bi)], |b| {
                        b.apps(
                            b.c0(ep_fin),
                            &[
                                two_xor(b, b.var("na"), b.var("nb")),
                                b.app2(arith.pos_mul, b.var("sa"), b.var("sb")),
                                b.app2(arith.bin_add, b.var("ea_"), b.var("eb_")),
                            ],
                        )
                    });
                    b.apps(
                        eprec,
                        &[mep, b.c0(ep_nan), b_inf, b_zero, b_fin, b.var("lb")],
                    )
                })
            };
            bind_lams(b, &[("fmt", ft), ("a", m), ("b_", m)], |b| {
                let ea = b.app2(meaning_to_ep, b.var("fmt"), b.var("a"));
                let eb = b.app2(meaning_to_ep, b.var("fmt"), b.var("b_"));
                let comb = bind_lams(b, &[("la", ep), ("lb", ep)], |b| {
                    let mep = b.lam("_", ep, |_| ep);
                    b.apps(
                        eprec,
                        &[
                            mep,
                            b.c0(ep_nan),
                            build_a_inf(b, mep),
                            build_a_zero(b, mep),
                            build_a_fin(b, mep),
                            b.var("la"),
                        ],
                    )
                });
                b.apps(comb, &[ea, eb])
            })
        },
    )?;

    // 19. ieee_add : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_add = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, b.arrow(m, m))))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        b.lam("b_", m, |b| {
                            b.apps(
                                b.c0(ieee_add_ep),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.app2(meaning_to_ep, b.var("fmt"), b.var("a")),
                                    b.var("b_"),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 20. ieee_sub : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_sub = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, b.arrow(m, m))))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        b.lam("b_", m, |b| {
                            b.apps(
                                b.c0(ieee_add),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.var("a"),
                                    b.app1(basic.ieee_negate, b.var("b_")),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 21. ieee_mul : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_mul = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, b.arrow(m, m))))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let ep = b.c0(ep_ty);
            let eprec = b.c_level(ep_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        b.lam("b_", m, |b| {
                            let mep = b.lam("_", ep, |_| m);
                            let cm = b.lam("_", two, |_| m);
                            let c_inf = b.lam("n", two, |b| {
                                b.case_two(
                                    cm,
                                    b.c0(ieee.ieee_pos_inf),
                                    b.c0(ieee.ieee_neg_inf),
                                    b.var("n"),
                                )
                            });
                            let c_zero = b.lam("n", two, |b| {
                                b.case_two(
                                    cm,
                                    b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                                    b.c0(ieee.ieee_neg_zero),
                                    b.var("n"),
                                )
                            });
                            let c_fin = b.lam("n", two, |b| {
                                b.lam("s", p, |b| {
                                    b.lam("e", bi, |b| {
                                        b.apps(
                                            b.c0(ieee_round_dyadic),
                                            &[
                                                b.var("fmt"),
                                                b.var("dir"),
                                                b.var("n"),
                                                b.var("s"),
                                                b.var("e"),
                                                b.two_zero(),
                                            ],
                                        )
                                    })
                                })
                            });
                            b.apps(
                                eprec,
                                &[
                                    mep,
                                    b.c0(ieee.ieee_nan),
                                    c_inf,
                                    c_zero,
                                    c_fin,
                                    b.apps(
                                        b.c0(exact_mul_ep),
                                        &[b.var("fmt"), b.var("a"), b.var("b_")],
                                    ),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 22. ieee_fma : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_fma = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, b.arrow(m, b.arrow(m, m)))))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        b.lam("b_", m, |b| {
                            b.lam("c", m, |b| {
                                b.apps(
                                    b.c0(ieee_add_ep),
                                    &[
                                        b.var("fmt"),
                                        b.var("dir"),
                                        b.apps(
                                            b.c0(exact_mul_ep),
                                            &[b.var("fmt"), b.var("a"), b.var("b_")],
                                        ),
                                        b.var("c"),
                                    ],
                                )
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 23. ieee_from_bin_int : IeeeFormat -> IeeeRoundDir -> BinInt -> IeeeMeaning
    let ieee_from_bin_int = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let bi = b.c0(bin.bin_int);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(bi, m)))
        },
        |b| {
            let ft = b.c0(fmt_ty);
            let dt = b.c0(dir_ty);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let m = b.c0(ieee.ieee_meaning);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("n", bi, |b| {
                        let mb = b.lam("_", bi, |_| m);
                        let bz = b.app1(ieee.ieee_finite, b.c0(bin.bin_zero));
                        let bp = b.lam("a", p, |b| {
                            b.apps(
                                b.c0(ieee_round_dyadic),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.two_zero(),
                                    b.var("a"),
                                    b.c0(bin.bin_zero),
                                    b.two_zero(),
                                ],
                            )
                        });
                        let bn = b.lam("a", p, |b| {
                            b.apps(
                                b.c0(ieee_round_dyadic),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.two_one(),
                                    b.var("a"),
                                    b.c0(bin.bin_zero),
                                    b.two_zero(),
                                ],
                            )
                        });
                        b.apps(brec, &[mb, bz, bp, bn, b.var("n")])
                    })
                })
            })
        },
    )?;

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

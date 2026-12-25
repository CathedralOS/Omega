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
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let prec = builder.c_level(bin.pos_rec, 0);
            builder.lam("x", pos_type, |builder| {
                let motive = builder.lam("_", pos_type, |_| pos_type);
                let step = |builder: &Builder<'_>| {
                    builder.lam("_r", pos_type, |builder| {
                        builder.lam("ih", pos_type, |builder| {
                            builder.app1(arith.pos_succ, builder.var("ih"))
                        })
                    })
                };
                builder.apps(
                    prec,
                    &[
                        motive,
                        builder.c0(bin.pos_one),
                        step(builder),
                        step(builder),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // 7. count_double : Count -> Count; pos_to_count : BinPos -> Count
    let count_double = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(basic.count), builder.c0(basic.count)),
        |builder| {
            let ct = builder.c0(basic.count);
            let crec = builder.c_level(basic.count_rec, 0);
            builder.lam("c", ct, |builder| {
                let motive = builder.lam("_", ct, |_| ct);
                let cs = builder.lam("_k", ct, |builder| {
                    builder.lam("ih", ct, |builder| {
                        builder.app1(
                            basic.count_s,
                            builder.app1(basic.count_s, builder.var("ih")),
                        )
                    })
                });
                builder.apps(
                    crec,
                    &[motive, builder.c0(basic.count_z), cs, builder.var("c")],
                )
            })
        },
    )?;

    let pos_to_count = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(basic.count)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let ct = builder.c0(basic.count);
            let prec = builder.c_level(bin.pos_rec, 0);
            builder.lam("n", pos_type, |builder| {
                let motive = builder.lam("_", pos_type, |_| ct);
                let c1 = builder.app1(basic.count_s, builder.c0(basic.count_z));
                let c0 = builder.lam("_r", pos_type, |builder| {
                    builder.lam("ih", ct, |builder| {
                        builder.app1(count_double, builder.var("ih"))
                    })
                });
                let c1s = builder.lam("_r", pos_type, |builder| {
                    builder.lam("ih", ct, |builder| {
                        builder.app1(basic.count_s, builder.app1(count_double, builder.var("ih")))
                    })
                });
                builder.apps(prec, &[motive, c1, c0, c1s, builder.var("n")])
            })
        },
    )?;

    // 8. shr_loop : Count -> BinInt -> Two -> Two -> ShrRoundRes
    //    Tail-recursive right shift by `n` bits maintaining `(q_opt, half_bit, sticky_bit)`.
    let shr_loop = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(basic.count);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let shr = builder.c0(shr_ty);
            builder.arrow(
                ct,
                builder.arrow(bi, builder.arrow(two, builder.arrow(two, shr))),
            )
        },
        |builder| {
            let ct = builder.c0(basic.count);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let shr = builder.c0(shr_ty);
            let crec = builder.c_level(basic.count_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let fn_ty = builder.arrow(bi, builder.arrow(two, builder.arrow(two, shr)));
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("_", ct, |_| fn_ty);
                let cz = bind_lams(builder, &[("q", bi), ("h", two), ("s", two)], |builder| {
                    builder.apps(
                        builder.c0(shr_mk),
                        &[builder.var("q"), builder.var("h"), builder.var("s")],
                    )
                });
                let p_step = |builder: &Builder<'_>, bit: TermHandle| {
                    bind_lams(builder, &[("r", pos_type), ("_ihp", shr)], |builder| {
                        builder.apps(
                            builder.var("ih"),
                            &[
                                builder.app1(bin.bin_pos_ctor, builder.var("r")),
                                bit,
                                two_or(builder, builder.var("h"), builder.var("s")),
                            ],
                        )
                    })
                };
                let cs = bind_lams(
                    builder,
                    &[("_k", ct), ("ih", fn_ty), ("q", bi), ("h", two), ("s", two)],
                    |builder| {
                        let mb = builder.lam("_", bi, |_| shr);
                        let b0 = builder.apps(
                            builder.var("ih"),
                            &[
                                builder.c0(bin.bin_zero),
                                builder.two_zero(),
                                two_or(builder, builder.var("h"), builder.var("s")),
                            ],
                        );
                        let bp = builder.lam("a", pos_type, |builder| {
                            let mp = builder.lam("_", pos_type, |_| shr);
                            let p1 = builder.apps(
                                builder.var("ih"),
                                &[
                                    builder.c0(bin.bin_zero),
                                    builder.two_one(),
                                    two_or(builder, builder.var("h"), builder.var("s")),
                                ],
                            );
                            builder.apps(
                                prec,
                                &[
                                    mp,
                                    p1,
                                    p_step(builder, builder.two_zero()),
                                    p_step(builder, builder.two_one()),
                                    builder.var("a"),
                                ],
                            )
                        });
                        let bn = builder.lam("_a", pos_type, |builder| {
                            builder.apps(
                                builder.c0(shr_mk),
                                &[
                                    builder.c0(bin.bin_zero),
                                    builder.two_zero(),
                                    builder.two_one(),
                                ],
                            )
                        });
                        builder.apps(brec, &[mb, b0, bp, bn, builder.var("q")])
                    },
                );
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // 9. ieee_decode : IeeeFormat -> BinPos -> DecodedFin
    //    Decodes a nonzero finite magnitude `mag` in format `fmt` into `sig * 2^exp`.
    let ieee_decode = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(fmt_ty),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(dec_ty)),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(basic.split_bits_ty);
            let bl = builder.c0(basic.bit_list);
            let dt = builder.c0(dec_ty);
            let frec = builder.c_level(fmt_rec, 0);
            let srec = builder.c_level(basic.split_bits_rec, 0);
            let decode_fmt =
                |builder: &Builder<'_>, frac_bits: u32, emin_abs: u128, bias_pm1: u128| {
                    let c_fb = count_lit(builder, basic.count_z, basic.count_s, frac_bits);
                    let emin = bi_lit(builder, bin, true, emin_abs);
                    let bias = bi_lit(builder, bin, false, bias_pm1);
                    let ms = builder.lam("_", sb, |_| dt);
                    let br_s = builder.lam("q", pos_type, |builder| {
                        builder.app2(dec_mk, builder.var("q"), emin)
                    });
                    let br_f = builder.lam("eb", pos_type, |builder| {
                        builder.lam("frac", bl, |builder| {
                            let sig = builder.app2(
                                basic.prepend_bits,
                                builder.var("frac"),
                                builder.c0(bin.pos_one),
                            );
                            let exp = builder.app2(
                                arith.bin_sub,
                                builder.app1(bin.bin_pos_ctor, builder.var("eb")),
                                bias,
                            );
                            builder.app2(dec_mk, sig, exp)
                        })
                    });
                    builder.apps(
                        srec,
                        &[
                            ms,
                            br_s,
                            br_f,
                            builder.app2(basic.split_bits, c_fb, builder.var("mag")),
                        ],
                    )
                };
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag", pos_type, |builder| {
                    let mf = builder.lam("_", ft, |_| dt);
                    builder.apps(
                        frec,
                        &[
                            mf,
                            decode_fmt(builder, 23, 149, 150),
                            decode_fmt(builder, 52, 1074, 1075),
                            builder.var("fmt"),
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
        |builder| {
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            builder.arrow(
                dt,
                builder.arrow(
                    two,
                    builder.arrow(two, builder.arrow(two, builder.arrow(two, two))),
                ),
            )
        },
        |builder| {
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let drec = builder.c_level(dir_rec, 0);
            builder.lam("dir", dt, |builder| {
                builder.lam("neg", two, |builder| {
                    builder.lam("q_odd", two, |builder| {
                        builder.lam("half", two, |builder| {
                            builder.lam("sticky", two, |builder| {
                                let md = builder.lam("_", dt, |_| two);
                                let inexact =
                                    two_or(builder, builder.var("half"), builder.var("sticky"));
                                let rne = two_and(
                                    builder,
                                    builder.var("half"),
                                    two_or(builder, builder.var("sticky"), builder.var("q_odd")),
                                );
                                let rtz = builder.two_zero();
                                let rtp =
                                    two_and(builder, two_not(builder, builder.var("neg")), inexact);
                                let rtn = two_and(builder, builder.var("neg"), inexact);
                                builder.apps(drec, &[md, rne, rtz, rtp, rtn, builder.var("dir")])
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
        |builder| {
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                dt,
                builder.arrow(two, builder.arrow(pos_type, meaning_type)),
            )
        },
        |builder| {
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let drec = builder.c_level(dir_rec, 0);
            builder.lam("dir", dt, |builder| {
                builder.lam("neg", two, |builder| {
                    builder.lam("max_mag", pos_type, |builder| {
                        let md = builder.lam("_", dt, |_| meaning_type);
                        let cm = builder.lam("_", two, |_| meaning_type);
                        let signed_inf = builder.case_two(
                            cm,
                            builder.c0(ieee.ieee_pos_inf),
                            builder.c0(ieee.ieee_neg_inf),
                            builder.var("neg"),
                        );
                        let signed_max = builder.case_two(
                            cm,
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_pos_ctor, builder.var("max_mag")),
                            ),
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_neg_ctor, builder.var("max_mag")),
                            ),
                            builder.var("neg"),
                        );
                        let rtp = builder.case_two(
                            cm,
                            builder.c0(ieee.ieee_pos_inf),
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_neg_ctor, builder.var("max_mag")),
                            ),
                            builder.var("neg"),
                        );
                        let rtn = builder.case_two(
                            cm,
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_pos_ctor, builder.var("max_mag")),
                            ),
                            builder.c0(ieee.ieee_neg_inf),
                            builder.var("neg"),
                        );
                        builder.apps(
                            drec,
                            &[md, signed_inf, signed_max, rtp, rtn, builder.var("dir")],
                        )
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
        |builder| builder.arrow(builder.c0(basic.count), builder.c0(bin.bin_int)),
        |builder| {
            let ct = builder.c0(basic.count);
            let bi = builder.c0(bin.bin_int);
            let crec = builder.c_level(basic.count_rec, 0);
            builder.lam("c", ct, |builder| {
                let meaning_type = builder.lam("_", ct, |_| bi);
                let cs = builder.lam("_k", ct, |builder| {
                    builder.lam("ih", bi, |builder| {
                        builder.app1(arith.bin_succ, builder.var("ih"))
                    })
                });
                builder.apps(
                    crec,
                    &[meaning_type, builder.c0(bin.bin_zero), cs, builder.var("c")],
                )
            })
        },
    )?;

    // scan_sig : Count -> BinPos -> ScanState
    //   `scan_sig (p - 1) sig` extracts top `p` bits, half bit, sticky bit, and dropped bit count
    //   in ONE single pass over `sig` (zero call-by-name duplication of `sig`!).
    let scan_sig = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(basic.count),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(scan_ty)),
            )
        },
        |builder| {
            let ct = builder.c0(basic.count);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let sc = builder.c0(scan_ty);
            let prec = builder.c_level(bin.pos_rec, 0);
            let screc = builder.c_level(scan_rec, 0);
            let crec = builder.c_level(basic.count_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let step_rem_zero = |builder: &Builder<'_>, is_one: bool| {
                let mb = builder.lam("_", bi, |_| sc);
                let d_z = builder.apps(
                    builder.c0(scan_mk),
                    &[
                        builder.c0(basic.count_z),
                        builder.var("q"),
                        if is_one {
                            builder.two_one()
                        } else {
                            builder.two_zero()
                        },
                        builder.two_zero(),
                        builder.app1(bin.bin_pos_ctor, builder.c0(bin.pos_one)),
                    ],
                );
                let d_p = builder.lam("d", pos_type, |builder| {
                    builder.apps(
                        builder.c0(scan_mk),
                        &[
                            builder.c0(basic.count_z),
                            builder.var("q"),
                            builder.var("h"),
                            if is_one {
                                builder.two_one()
                            } else {
                                builder.var("s")
                            },
                            builder.app1(
                                bin.bin_pos_ctor,
                                builder.app1(arith.pos_succ, builder.var("d")),
                            ),
                        ],
                    )
                });
                let d_n = builder.lam("_", pos_type, |builder| {
                    builder.apps(
                        builder.c0(scan_mk),
                        &[
                            builder.c0(basic.count_z),
                            builder.var("q"),
                            builder.var("h"),
                            builder.var("s"),
                            builder.var("dr"),
                        ],
                    )
                });
                builder.apps(brec, &[mb, d_z, d_p, d_n, builder.var("dr")])
            };
            let step_rem_succ = |builder: &Builder<'_>, is_one: bool| {
                bind_lams(builder, &[("k", ct), ("_ihc", sc)], |builder| {
                    let ctor = if is_one { bin.pos_x1 } else { bin.pos_x0 };
                    let next_q = builder.app1(ctor, builder.var("q"));
                    builder.apps(
                        builder.c0(scan_mk),
                        &[
                            builder.var("k"),
                            next_q,
                            builder.two_zero(),
                            builder.two_zero(),
                            builder.c0(bin.bin_zero),
                        ],
                    )
                })
            };
            let step = |builder: &Builder<'_>, is_one: bool| {
                bind_lams(builder, &[("_r", pos_type), ("ih", sc)], |builder| {
                    let msc = builder.lam("_", sc, |_| sc);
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
                            let mc = builder.lam("_", ct, |_| sc);
                            let c_z = step_rem_zero(builder, is_one);
                            let c_s = step_rem_succ(builder, is_one);
                            builder.apps(crec, &[mc, c_z, c_s, builder.var("rem")])
                        },
                    );
                    builder.apps(screc, &[msc, br, builder.var("ih")])
                })
            };
            bind_lams(builder, &[("pm1", ct), ("sig", pos_type)], |builder| {
                let mp = builder.lam("_", pos_type, |_| sc);
                let base = builder.apps(
                    builder.c0(scan_mk),
                    &[
                        builder.var("pm1"),
                        builder.c0(bin.pos_one),
                        builder.two_zero(),
                        builder.two_zero(),
                        builder.c0(bin.bin_zero),
                    ],
                );
                builder.apps(
                    prec,
                    &[
                        mp,
                        base,
                        step(builder, false),
                        step(builder, true),
                        builder.var("sig"),
                    ],
                )
            })
        },
    )?;

    // 12. ieee_round_dyadic_fmt : (per-format helper)
    //     Round `(-1)^neg * (sig + eps) * 2^exp` in ONE single pass over `sig`.
    #[rustfmt::skip]
    let round_dyadic_for = |builder: &Builder<'_>,
                            p_bits: u128,
                            frac_bits: u32,
                            emin_sub_abs: u128,
                            emax_unbiased: u128,
                            bias_pm1: u128,
                            max_fin_mag: u128| {
        let pos_type = builder.c0(bin.bin_pos);
        let bi = builder.c0(bin.bin_int);
        let ct = builder.c0(basic.count);
        let two = builder.two();
        let meaning_type = builder.c0(ieee.ieee_meaning);
        let shr = builder.c0(shr_ty);
        let sc = builder.c0(scan_ty);
        let sb = builder.c0(basic.split_bits_ty);
        let bl_ty = builder.c0(basic.bit_list);
        let brec = builder.c_level(bin.bin_int_rec, 0);
        let prec = builder.c_level(bin.pos_rec, 0);
        let shrec = builder.c_level(shr_rec, 0);
        let screc = builder.c_level(scan_rec, 0);
        let crec = builder.c_level(basic.count_rec, 0);
        let srec = builder.c_level(basic.split_bits_rec, 0);

        let p_pos = pos_lit(builder, bin, p_bits);
        let emin = bi_lit(builder, bin, true, emin_sub_abs);
        let emax = bi_lit(builder, bin, false, emax_unbiased);
        let bias = bi_lit(builder, bin, false, bias_pm1);
        let two_p = pos_lit(builder, bin, 1u128 << p_bits);
        let two_pm1 = pos_lit(builder, bin, 1u128 << (p_bits - 1));
        let max_mag = pos_lit(builder, bin, max_fin_mag);
        let c_fb = count_lit(builder, basic.count_z, basic.count_s, frac_bits);

        // Emit an already-normalized `(qf, ef)` (with `qf < 2^p`).
        let emit_in_range_or_ov = |builder: &Builder<'_>, qf: TermHandle, ef: TermHandle| {
            let ov = builder.app2(bin.bin_lt, emax, ef);
            let ov_res = builder.apps(
                builder.c0(dir_overflow),
                &[builder.var("dir"), builder.var("neg"), max_mag],
            );
            let in_range = {
                let is_sub = builder.app2(bin.pos_lt, qf, two_pm1);
                let norm_mag = {
                    let biased = builder.app2(arith.bin_add, ef, bias);
                    let mb2 = builder.lam("_", bi, |_| pos_type);
                    let bp2 = builder.lam("be", pos_type, |builder| {
                        let ms = builder.lam("_", sb, |_| pos_type);
                        let qf1 = builder.shift(qf, 0, 1);
                        builder.apps(
                            srec,
                            &[
                                ms,
                                builder.lam("x", pos_type, |builder| builder.var("x")),
                                builder.lam("_h", pos_type, |builder| {
                                    builder.lam("fr", bl_ty, |builder| {
                                        builder.app2(
                                            basic.prepend_bits,
                                            builder.var("fr"),
                                            builder.var("be"),
                                        )
                                    })
                                }),
                                builder.app2(basic.split_bits, c_fb, qf1),
                            ],
                        )
                    });
                    builder.apps(
                        brec,
                        &[
                            mb2,
                            qf,
                            bp2,
                            builder.lam("_", pos_type, |builder| builder.shift(qf, 0, 1)),
                            biased,
                        ],
                    )
                };
                let mag =
                    builder.case_two(builder.lam("_", two, |_| pos_type), norm_mag, qf, is_sub);
                let signed_fin = builder.lam("mag_", pos_type, |builder| {
                    let cm = builder.lam("_", two, |_| meaning_type);
                    builder.case_two(
                        cm,
                        builder.app1(
                            ieee.ieee_finite,
                            builder.app1(bin.bin_pos_ctor, builder.var("mag_")),
                        ),
                        builder.app1(
                            ieee.ieee_finite,
                            builder.app1(bin.bin_neg_ctor, builder.var("mag_")),
                        ),
                        builder.var("neg"),
                    )
                });
                builder.apps(signed_fin, &[mag])
            };
            let cm = builder.lam("_", two, |_| meaning_type);
            builder.case_two(cm, in_range, ov_res, ov)
        };

        // Round `(q_opt, half, sticky)` at `target_exp`.
        let finalize_pos = |builder: &Builder<'_>,
                            q: TermHandle,
                            target_exp: TermHandle,
                            half: TermHandle,
                            sticky: TermHandle| {
            let q_odd = builder.apps(
                prec,
                &[
                    builder.lam("_", pos_type, |_| two),
                    builder.two_one(),
                    builder.lam("_", pos_type, |builder| {
                        builder.lam("_", two, |builder| builder.two_zero())
                    }),
                    builder.lam("_", pos_type, |builder| {
                        builder.lam("_", two, |builder| builder.two_one())
                    }),
                    q,
                ],
            );
            let rup = builder.apps(
                builder.c0(dir_round_up),
                &[builder.var("dir"), builder.var("neg"), q_odd, half, sticky],
            );
            let br_no = emit_in_range_or_ov(builder, q, target_exp);
            let br_up = {
                let q1_lam = builder.lam("q1", pos_type, |builder| {
                    let te1 = builder.shift(target_exp, 0, 1);
                    let carry = builder.app2(bin.pos_eq, builder.var("q1"), two_p);
                    let cm = builder.lam("_", two, |_| meaning_type);
                    builder.case_two(
                        cm,
                        emit_in_range_or_ov(builder, builder.var("q1"), te1),
                        emit_in_range_or_ov(builder, two_pm1, builder.app1(arith.bin_succ, te1)),
                        carry,
                    )
                });
                builder.apps(q1_lam, &[builder.app1(arith.pos_succ, q)])
            };
            let cm = builder.lam("_", two, |_| meaning_type);
            builder.case_two(cm, br_no, br_up, rup)
        };

        let msc = builder.lam("_", sc, |_| meaning_type);
        let br_scan = builder.lam("rem", ct, |builder| {
            builder.lam("q", pos_type, |builder| {
                builder.lam("h", two, |builder| {
                    builder.lam("s", two, |builder| {
                        builder.lam("dr", bi, |builder| {
                            // exp_q = exp + dr
                            let exp_q =
                                builder.app2(arith.bin_add, builder.var("exp"), builder.var("dr"));
                            let diff = builder.app2(arith.bin_sub, exp_q, emin);
                            let mb = builder.lam("_", bi, |_| meaning_type);
                            // exp_q == emin:
                            let d_zero = finalize_pos(
                                builder,
                                builder.var("q"),
                                emin,
                                builder.var("h"),
                                two_or(builder, builder.var("s"), builder.var("in_sticky")),
                            );
                            // exp_q > emin (avail = exp_q - emin > 0):
                            let d_pos = builder.lam("avail", pos_type, |builder| {
                                let exp_q_1 = builder.app2(
                                    arith.bin_add,
                                    builder.var("exp"),
                                    builder.var("dr"),
                                );
                                let mc = builder.lam("_", ct, |_| meaning_type);
                                let rem_z = finalize_pos(
                                    builder,
                                    builder.var("q"),
                                    exp_q_1,
                                    builder.var("h"),
                                    two_or(builder, builder.var("s"), builder.var("in_sticky")),
                                );
                                let rem_s = builder.lam("_k", ct, |builder| {
                                    builder.lam("_ihc", meaning_type, |builder| {
                                        let rem_bi = builder.app1(count_to_bin, builder.var("rem"));
                                        let avail_bi =
                                            builder.app1(bin.bin_pos_ctor, builder.var("avail"));
                                        let exp_q_2 = builder.app2(
                                            arith.bin_add,
                                            builder.var("exp"),
                                            builder.var("dr"),
                                        );
                                        let cm = builder.lam("_", two, |_| meaning_type);
                                        let use_avail = finalize_pos(
                                            builder,
                                            builder.app2(
                                                basic.prepend_zeros,
                                                builder.app1(pos_to_count, builder.var("avail")),
                                                builder.var("q"),
                                            ),
                                            emin,
                                            builder.var("h"),
                                            two_or(
                                                builder,
                                                builder.var("s"),
                                                builder.var("in_sticky"),
                                            ),
                                        );
                                        let use_rem = finalize_pos(
                                            builder,
                                            builder.app2(
                                                basic.prepend_zeros,
                                                builder.var("rem"),
                                                builder.var("q"),
                                            ),
                                            builder.app2(arith.bin_sub, exp_q_2, rem_bi),
                                            builder.var("h"),
                                            two_or(
                                                builder,
                                                builder.var("s"),
                                                builder.var("in_sticky"),
                                            ),
                                        );
                                        builder.case_two(
                                            cm,
                                            use_rem,
                                            use_avail,
                                            builder.app2(bin.bin_lt, avail_bi, rem_bi),
                                        )
                                    })
                                });
                                builder.apps(crec, &[mc, rem_z, rem_s, builder.var("rem")])
                            });
                            // exp_q < emin (subnormal right shift by rsh = emin - exp_q > 0):
                            let d_neg = builder.lam("rsh", pos_type, |builder| {
                                let too_far = builder.app2(bin.pos_lt, p_pos, builder.var("rsh"));
                                let ms = builder.lam("_", two, |_| shr);
                                let far = builder.apps(
                                    builder.c0(shr_mk),
                                    &[
                                        builder.c0(bin.bin_zero),
                                        builder.two_zero(),
                                        builder.two_one(),
                                    ],
                                );
                                let near = builder.apps(
                                    builder.c0(shr_loop),
                                    &[
                                        builder.app1(pos_to_count, builder.var("rsh")),
                                        builder.app1(bin.bin_pos_ctor, builder.var("q")),
                                        builder.two_zero(),
                                        two_or(
                                            builder,
                                            builder.var("h"),
                                            two_or(
                                                builder,
                                                builder.var("s"),
                                                builder.var("in_sticky"),
                                            ),
                                        ),
                                    ],
                                );
                                let shr_res = builder.case_two(ms, near, far, too_far);
                                let msh = builder.lam("_", shr, |_| meaning_type);
                                let finish_sub = builder.lam("q_opt", bi, |builder| {
                                    builder.lam("half", two, |builder| {
                                        builder.lam("sticky", two, |builder| {
                                            let cm = builder.lam("_", two, |_| meaning_type);
                                            let signed_zero = builder.case_two(
                                                cm,
                                                builder.app1(
                                                    ieee.ieee_finite,
                                                    builder.c0(bin.bin_zero),
                                                ),
                                                builder.c0(ieee.ieee_neg_zero),
                                                builder.var("neg"),
                                            );
                                            let min_sub = builder.case_two(
                                                cm,
                                                builder.app1(
                                                    ieee.ieee_finite,
                                                    builder.app1(
                                                        bin.bin_pos_ctor,
                                                        builder.c0(bin.pos_one),
                                                    ),
                                                ),
                                                builder.app1(
                                                    ieee.ieee_finite,
                                                    builder.app1(
                                                        bin.bin_neg_ctor,
                                                        builder.c0(bin.pos_one),
                                                    ),
                                                ),
                                                builder.var("neg"),
                                            );
                                            let mb2 = builder.lam("_", bi, |_| meaning_type);
                                            let b_z = {
                                                let rup = builder.apps(
                                                    builder.c0(dir_round_up),
                                                    &[
                                                        builder.var("dir"),
                                                        builder.var("neg"),
                                                        builder.two_zero(),
                                                        builder.var("half"),
                                                        builder.var("sticky"),
                                                    ],
                                                );
                                                builder.case_two(cm, signed_zero, min_sub, rup)
                                            };
                                            let b_p = builder.lam("qs", pos_type, |builder| {
                                                finalize_pos(
                                                    builder,
                                                    builder.var("qs"),
                                                    emin,
                                                    builder.var("half"),
                                                    builder.var("sticky"),
                                                )
                                            });
                                            let b_n = builder.lam("_", pos_type, |builder| {
                                                builder.c0(ieee.ieee_nan)
                                            });
                                            builder.apps(
                                                brec,
                                                &[mb2, b_z, b_p, b_n, builder.var("q_opt")],
                                            )
                                        })
                                    })
                                });
                                builder.apps(shrec, &[msh, finish_sub, shr_res])
                            });
                            builder.apps(brec, &[mb, d_zero, d_pos, d_neg, diff])
                        })
                    })
                })
            })
        });
        builder.apps(
            screc,
            &[
                msc,
                br_scan,
                builder.app2(scan_sig, c_fb, builder.var("sig")),
            ],
        )
    };

    #[rustfmt::skip]
    let ieee_round_dyadic = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(
                        two,
                        builder.arrow(
                            pos_type,
                            builder.arrow(bi, builder.arrow(two, meaning_type)),
                        ),
                    ),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let frec = builder.c_level(fmt_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("neg", two, |builder| {
                        builder.lam("sig", pos_type, |builder| {
                            builder.lam("exp", bi, |builder| {
                                builder.lam("in_sticky", two, |builder| {
                                    let mf = builder.lam("_", ft, |_| meaning_type);
                                    builder.apps(
                                        frec,
                                        &[
                                            mf,
                                            round_dyadic_for(
                                                builder,
                                                24,
                                                23,
                                                149,
                                                104,
                                                150,
                                                0x7f7f_ffff,
                                            ),
                                            round_dyadic_for(
                                                builder,
                                                53,
                                                52,
                                                1074,
                                                971,
                                                1075,
                                                0x7fef_ffff_ffff_ffff,
                                            ),
                                            builder.var("fmt"),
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
        |builder| builder.arrow(builder.c0(dir_ty), builder.c0(ieee.ieee_meaning)),
        |builder| {
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let drec = builder.c_level(dir_rec, 0);
            let pz = builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero));
            builder.lam("dir", dt, |builder| {
                let md = builder.lam("_", dt, |_| meaning_type);
                builder.apps(
                    drec,
                    &[
                        md,
                        pz,
                        pz,
                        pz,
                        builder.c0(ieee.ieee_neg_zero),
                        builder.var("dir"),
                    ],
                )
            })
        },
    )?;

    // 14. add_dyadic_ordered :
    //     (fmt, dir, neg1, sig1, exp1, neg2, sig2, exp2) -> IeeeMeaning
    //     Assumes `exp1 >= exp2`!
    #[rustfmt::skip]
    let add_dyadic_ordered = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(
                        two,
                        builder.arrow(
                            pos_type,
                            builder.arrow(
                                bi,
                                builder.arrow(
                                    two,
                                    builder.arrow(pos_type, builder.arrow(bi, meaning_type)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let frec = builder.c_level(fmt_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("neg1", two, |builder| {
                        builder.lam("sig1", pos_type, |builder| {
                            builder.lam("exp1", bi, |builder| {
                                builder.lam("neg2", two, |builder| {
                                    builder.lam("sig2", pos_type, |builder| {
                                        builder.lam("exp2", bi, |builder| {
                                            let combine_exact =
                                                |builder: &Builder<'_>, s1: TermHandle| {
                                                    let same = two_not(
                                                        builder,
                                                        two_xor(
                                                            builder,
                                                            builder.var("neg1"),
                                                            builder.var("neg2"),
                                                        ),
                                                    );
                                                    let cm =
                                                        builder.lam("_", two, |_| meaning_type);
                                                    let br_same = builder.apps(
                                                        builder.c0(ieee_round_dyadic),
                                                        &[
                                                            builder.var("fmt"),
                                                            builder.var("dir"),
                                                            builder.var("neg1"),
                                                            builder.app2(
                                                                arith.pos_add,
                                                                s1,
                                                                builder.var("sig2"),
                                                            ),
                                                            builder.var("exp2"),
                                                            builder.two_zero(),
                                                        ],
                                                    );
                                                    let br_opp = {
                                                        let diff = builder.app2(
                                                            arith.pos_sub_int,
                                                            s1,
                                                            builder.var("sig2"),
                                                        );
                                                        let mb =
                                                            builder.lam("_", bi, |_| meaning_type);
                                                        let b0 = builder
                                                            .app1(cancel_zero, builder.var("dir"));
                                                        let bp =
                                                            builder.lam("r", pos_type, |builder| {
                                                                builder.apps(
                                                                    builder.c0(ieee_round_dyadic),
                                                                    &[
                                                                        builder.var("fmt"),
                                                                        builder.var("dir"),
                                                                        builder.var("neg1"),
                                                                        builder.var("r"),
                                                                        builder.var("exp2"),
                                                                        builder.two_zero(),
                                                                    ],
                                                                )
                                                            });
                                                        let bn =
                                                            builder.lam("r", pos_type, |builder| {
                                                                builder.apps(
                                                                    builder.c0(ieee_round_dyadic),
                                                                    &[
                                                                        builder.var("fmt"),
                                                                        builder.var("dir"),
                                                                        builder.var("neg2"),
                                                                        builder.var("r"),
                                                                        builder.var("exp2"),
                                                                        builder.two_zero(),
                                                                    ],
                                                                )
                                                            });
                                                        builder.apps(brec, &[mb, b0, bp, bn, diff])
                                                    };
                                                    builder.case_two(cm, br_opp, br_same, same)
                                                };
                                            let diff_exp = builder.app2(
                                                arith.bin_sub,
                                                builder.var("exp1"),
                                                builder.var("exp2"),
                                            );
                                            let mb = builder.lam("_", bi, |_| meaning_type);
                                            let d_zero =
                                                combine_exact(builder, builder.var("sig1"));
                                            let d_pos = builder.lam("d", pos_type, |builder| {
                                                let pad_p = builder.apps(
                                                    frec,
                                                    &[
                                                        builder.lam("_", ft, |_| pos_type),
                                                        pos_lit(builder, bin, 27),
                                                        pos_lit(builder, bin, 56),
                                                        builder.var("fmt"),
                                                    ],
                                                );
                                                let max_d = builder.app2(
                                                    arith.pos_add,
                                                    builder.app1(pos_bit_len, builder.var("sig2")),
                                                    pad_p,
                                                );
                                                let is_far = builder.app2(
                                                    bin.pos_lt,
                                                    max_d,
                                                    builder.var("d"),
                                                );
                                                let br_near = combine_exact(
                                                    builder,
                                                    builder.app2(
                                                        basic.prepend_zeros,
                                                        builder
                                                            .app1(pos_to_count, builder.var("d")),
                                                        builder.var("sig1"),
                                                    ),
                                                );
                                                let br_far = {
                                                    let pad_ct = builder.apps(
                                                        frec,
                                                        &[
                                                            builder.lam("_", ft, |_| {
                                                                builder.c0(basic.count)
                                                            }),
                                                            count_lit(
                                                                builder,
                                                                basic.count_z,
                                                                basic.count_s,
                                                                27,
                                                            ),
                                                            count_lit(
                                                                builder,
                                                                basic.count_z,
                                                                basic.count_s,
                                                                56,
                                                            ),
                                                            builder.var("fmt"),
                                                        ],
                                                    );
                                                    let pad_bi = builder.apps(
                                                        frec,
                                                        &[
                                                            builder.lam("_", ft, |_| bi),
                                                            bi_lit(builder, bin, false, 27),
                                                            bi_lit(builder, bin, false, 56),
                                                            builder.var("fmt"),
                                                        ],
                                                    );
                                                    let s1_hi = builder.app2(
                                                        basic.prepend_zeros,
                                                        pad_ct,
                                                        builder.var("sig1"),
                                                    );
                                                    let e_grid = builder.app2(
                                                        arith.bin_sub,
                                                        builder.var("exp1"),
                                                        pad_bi,
                                                    );
                                                    let same = two_not(
                                                        builder,
                                                        two_xor(
                                                            builder,
                                                            builder.var("neg1"),
                                                            builder.var("neg2"),
                                                        ),
                                                    );
                                                    let s1_adj = builder.case_two(
                                                        builder.lam("_", two, |_| pos_type),
                                                        {
                                                            // s1_hi - 1 (>= 2^27 - 1 > 0)
                                                            let pred = builder
                                                                .app1(arith.pos_pred_int, s1_hi);
                                                            builder.apps(
                                                                brec,
                                                                &[
                                                                    builder
                                                                        .lam("_", bi, |_| pos_type),
                                                                    builder.c0(bin.pos_one),
                                                                    builder.lam(
                                                                        "r",
                                                                        pos_type,
                                                                        |builder| builder.var("r"),
                                                                    ),
                                                                    builder.lam(
                                                                        "_",
                                                                        pos_type,
                                                                        |builder| {
                                                                            builder.c0(bin.pos_one)
                                                                        },
                                                                    ),
                                                                    pred,
                                                                ],
                                                            )
                                                        },
                                                        s1_hi,
                                                        same,
                                                    );
                                                    builder.apps(
                                                        builder.c0(ieee_round_dyadic),
                                                        &[
                                                            builder.var("fmt"),
                                                            builder.var("dir"),
                                                            builder.var("neg1"),
                                                            s1_adj,
                                                            e_grid,
                                                            builder.two_one(),
                                                        ],
                                                    )
                                                };
                                                let cm = builder.lam("_", two, |_| meaning_type);
                                                builder.case_two(cm, br_near, br_far, is_far)
                                            });
                                            let d_neg = builder.lam("_", pos_type, |builder| {
                                                builder.c0(ieee.ieee_nan)
                                            });
                                            builder
                                                .apps(brec, &[mb, d_zero, d_pos, d_neg, diff_exp])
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
    #[rustfmt::skip]
    let add_dyadic = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(
                        two,
                        builder.arrow(
                            pos_type,
                            builder.arrow(
                                bi,
                                builder.arrow(
                                    two,
                                    builder.arrow(pos_type, builder.arrow(bi, meaning_type)),
                                ),
                            ),
                        ),
                    ),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("neg1", two, |builder| {
                        builder.lam("sig1", pos_type, |builder| {
                            builder.lam("exp1", bi, |builder| {
                                builder.lam("neg2", two, |builder| {
                                    builder.lam("sig2", pos_type, |builder| {
                                        builder.lam("exp2", bi, |builder| {
                                            let cm = builder.lam("_", two, |_| meaning_type);
                                            let no_swap = builder.apps(
                                                builder.c0(add_dyadic_ordered),
                                                &[
                                                    builder.var("fmt"),
                                                    builder.var("dir"),
                                                    builder.var("neg1"),
                                                    builder.var("sig1"),
                                                    builder.var("exp1"),
                                                    builder.var("neg2"),
                                                    builder.var("sig2"),
                                                    builder.var("exp2"),
                                                ],
                                            );
                                            let swap = builder.apps(
                                                builder.c0(add_dyadic_ordered),
                                                &[
                                                    builder.var("fmt"),
                                                    builder.var("dir"),
                                                    builder.var("neg2"),
                                                    builder.var("sig2"),
                                                    builder.var("exp2"),
                                                    builder.var("neg1"),
                                                    builder.var("sig1"),
                                                    builder.var("exp1"),
                                                ],
                                            );
                                            builder.case_two(
                                                cm,
                                                no_swap,
                                                swap,
                                                builder.app2(
                                                    bin.bin_lt,
                                                    builder.var("exp1"),
                                                    builder.var("exp2"),
                                                ),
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
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let ep = builder.c0(ep_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(ep, builder.arrow(meaning_type, meaning_type)),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let ep = builder.c0(ep_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let dec = builder.c0(dec_ty);
            let two = builder.two();
            let eprec = builder.c_level(ep_rec, 0);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let drec = builder.c_level(dec_rec, 0);
            let build_c_inf = |builder: &Builder<'_>| {
                builder.lam("np", two, |builder| {
                    let mi = builder.lam("_", meaning_type, |_| meaning_type);
                    let cm = builder.lam("_", two, |_| meaning_type);
                    let same_inf = builder.case_two(
                        cm,
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.var("np"),
                    );
                    let r_ninf = builder.case_two(
                        cm,
                        builder.c0(ieee.ieee_nan),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.var("np"),
                    );
                    let r_pinf = builder.case_two(
                        cm,
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_nan),
                        builder.var("np"),
                    );
                    let r_fin = builder.lam("_q", bi, |builder| {
                        let cm = builder.lam("_", two, |_| meaning_type);
                        builder.case_two(
                            cm,
                            builder.c0(ieee.ieee_pos_inf),
                            builder.c0(ieee.ieee_neg_inf),
                            builder.var("np"),
                        )
                    });
                    builder.apps(
                        irec,
                        &[
                            mi,
                            builder.c0(ieee.ieee_nan),
                            r_ninf,
                            r_pinf,
                            same_inf,
                            r_fin,
                            builder.var("rhs"),
                        ],
                    )
                })
            };
            let build_c_zero = |builder: &Builder<'_>| {
                builder.lam("np", two, |builder| {
                    let mi = builder.lam("_", meaning_type, |_| meaning_type);
                    let cm = builder.lam("_", two, |_| meaning_type);
                    let r_nz = builder.case_two(
                        cm,
                        builder.app1(cancel_zero, builder.var("dir")),
                        builder.c0(ieee.ieee_neg_zero),
                        builder.var("np"),
                    );
                    let r_fin = builder.lam("q", bi, |builder| {
                        let mb = builder.lam("_", bi, |_| meaning_type);
                        let cm = builder.lam("_", two, |_| meaning_type);
                        let pz = builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero));
                        let q_z = builder.case_two(
                            cm,
                            pz,
                            builder.app1(cancel_zero, builder.var("dir")),
                            builder.var("np"),
                        );
                        let q_p = builder.lam("a", pos_type, |builder| {
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_pos_ctor, builder.var("a")),
                            )
                        });
                        let q_n = builder.lam("a", pos_type, |builder| {
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_neg_ctor, builder.var("a")),
                            )
                        });
                        builder.apps(brec, &[mb, q_z, q_p, q_n, builder.var("q")])
                    });
                    builder.apps(
                        irec,
                        &[
                            mi,
                            builder.c0(ieee.ieee_nan),
                            builder.c0(ieee.ieee_neg_inf),
                            builder.c0(ieee.ieee_pos_inf),
                            r_nz,
                            r_fin,
                            builder.var("rhs"),
                        ],
                    )
                })
            };
            let build_add_mag = |builder: &Builder<'_>, r_neg: TermHandle| {
                builder.lam("a", pos_type, |builder| {
                    let md = builder.lam("_", dec, |_| meaning_type);
                    let br = bind_lams(builder, &[("sr", pos_type), ("er", bi)], |builder| {
                        builder.apps(
                            builder.c0(add_dyadic),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("np"),
                                builder.var("sp"),
                                builder.var("ep_"),
                                r_neg,
                                builder.var("sr"),
                                builder.var("er"),
                            ],
                        )
                    });
                    builder.apps(
                        drec,
                        &[
                            md,
                            br,
                            builder.app2(ieee_decode, builder.var("fmt"), builder.var("a")),
                        ],
                    )
                })
            };
            let build_c_fin = |builder: &Builder<'_>| {
                bind_lams(
                    builder,
                    &[("np", two), ("sp", pos_type), ("ep_", bi)],
                    |builder| {
                        let round_lhs = builder.apps(
                            builder.c0(ieee_round_dyadic),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("np"),
                                builder.var("sp"),
                                builder.var("ep_"),
                                builder.two_zero(),
                            ],
                        );
                        let mi = builder.lam("_", meaning_type, |_| meaning_type);
                        let r_fin = builder.lam("q", bi, |builder| {
                            let mb = builder.lam("_", bi, |_| meaning_type);
                            let q_z = builder.apps(
                                builder.c0(ieee_round_dyadic),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.var("np"),
                                    builder.var("sp"),
                                    builder.var("ep_"),
                                    builder.two_zero(),
                                ],
                            );
                            builder.apps(
                                brec,
                                &[
                                    mb,
                                    q_z,
                                    build_add_mag(builder, builder.two_zero()),
                                    build_add_mag(builder, builder.two_one()),
                                    builder.var("q"),
                                ],
                            )
                        });
                        builder.apps(
                            irec,
                            &[
                                mi,
                                builder.c0(ieee.ieee_nan),
                                builder.c0(ieee.ieee_neg_inf),
                                builder.c0(ieee.ieee_pos_inf),
                                round_lhs,
                                r_fin,
                                builder.var("rhs"),
                            ],
                        )
                    },
                )
            };
            bind_lams(
                builder,
                &[("fmt", ft), ("dir", dt), ("lhs", ep), ("rhs", meaning_type)],
                |builder| {
                    let mep = builder.lam("_", ep, |_| meaning_type);
                    builder.apps(
                        eprec,
                        &[
                            mep,
                            builder.c0(ieee.ieee_nan),
                            build_c_inf(builder),
                            build_c_zero(builder),
                            build_c_fin(builder),
                            builder.var("lhs"),
                        ],
                    )
                },
            )
        },
    )?;

    // 17. meaning_to_ep : IeeeFormat -> IeeeMeaning -> ExactProd
    #[rustfmt::skip]
    let meaning_to_ep = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(fmt_ty),
                builder.arrow(builder.c0(ieee.ieee_meaning), builder.c0(ep_ty)),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let dec = builder.c0(dec_ty);
            let ep = builder.c0(ep_ty);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let drec = builder.c_level(dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("x", meaning_type, |builder| {
                    let mi = builder.lam("_", meaning_type, |_| ep);
                    let c_fin = builder.lam("q", bi, |builder| {
                        let mb = builder.lam("_", bi, |_| ep);
                        let mk = |builder: &Builder<'_>, neg: TermHandle| {
                            builder.lam("a", pos_type, |builder| {
                                let md = builder.lam("_", dec, |_| ep);
                                let br = builder.lam("s", pos_type, |builder| {
                                    builder.lam("e", bi, |builder| {
                                        builder.apps(
                                            builder.c0(ep_fin),
                                            &[neg, builder.var("s"), builder.var("e")],
                                        )
                                    })
                                });
                                builder.apps(
                                    drec,
                                    &[
                                        md,
                                        br,
                                        builder.app2(
                                            ieee_decode,
                                            builder.var("fmt"),
                                            builder.var("a"),
                                        ),
                                    ],
                                )
                            })
                        };
                        builder.apps(
                            brec,
                            &[
                                mb,
                                builder.app1(ep_zero, builder.two_zero()),
                                mk(builder, builder.two_zero()),
                                mk(builder, builder.two_one()),
                                builder.var("q"),
                            ],
                        )
                    });
                    builder.apps(
                        irec,
                        &[
                            mi,
                            builder.c0(ep_nan),
                            builder.app1(ep_inf, builder.two_one()),
                            builder.app1(ep_inf, builder.two_zero()),
                            builder.app1(ep_zero, builder.two_one()),
                            c_fin,
                            builder.var("x"),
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
        |builder| {
            let ft = builder.c0(fmt_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let ep = builder.c0(ep_ty);
            builder.arrow(
                ft,
                builder.arrow(meaning_type, builder.arrow(meaning_type, ep)),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let ep = builder.c0(ep_ty);
            let eprec = builder.c_level(ep_rec, 0);
            let build_a_inf = |builder: &Builder<'_>, mep: TermHandle| {
                builder.lam("na", two, |builder| {
                    let b_inf = builder.lam("nb", two, |builder| {
                        builder.app1(
                            ep_inf,
                            two_xor(builder, builder.var("na"), builder.var("nb")),
                        )
                    });
                    let b_zero = builder.lam("_nb", two, |builder| builder.c0(ep_nan));
                    let b_fin = bind_lams(
                        builder,
                        &[("nb", two), ("_sb", pos_type), ("_eb", bi)],
                        |builder| {
                            builder.app1(
                                ep_inf,
                                two_xor(builder, builder.var("na"), builder.var("nb")),
                            )
                        },
                    );
                    builder.apps(
                        eprec,
                        &[
                            mep,
                            builder.c0(ep_nan),
                            b_inf,
                            b_zero,
                            b_fin,
                            builder.var("lb"),
                        ],
                    )
                })
            };
            let build_a_zero = |builder: &Builder<'_>, mep: TermHandle| {
                builder.lam("na", two, |builder| {
                    let b_inf = builder.lam("_nb", two, |builder| builder.c0(ep_nan));
                    let b_zero = builder.lam("nb", two, |builder| {
                        builder.app1(
                            ep_zero,
                            two_xor(builder, builder.var("na"), builder.var("nb")),
                        )
                    });
                    let b_fin = bind_lams(
                        builder,
                        &[("nb", two), ("_sb", pos_type), ("_eb", bi)],
                        |builder| {
                            builder.app1(
                                ep_zero,
                                two_xor(builder, builder.var("na"), builder.var("nb")),
                            )
                        },
                    );
                    builder.apps(
                        eprec,
                        &[
                            mep,
                            builder.c0(ep_nan),
                            b_inf,
                            b_zero,
                            b_fin,
                            builder.var("lb"),
                        ],
                    )
                })
            };
            let build_a_fin = |builder: &Builder<'_>, mep: TermHandle| {
                bind_lams(
                    builder,
                    &[("na", two), ("sa", pos_type), ("ea_", bi)],
                    |builder| {
                        let b_inf = builder.lam("nb", two, |builder| {
                            builder.app1(
                                ep_inf,
                                two_xor(builder, builder.var("na"), builder.var("nb")),
                            )
                        });
                        let b_zero = builder.lam("nb", two, |builder| {
                            builder.app1(
                                ep_zero,
                                two_xor(builder, builder.var("na"), builder.var("nb")),
                            )
                        });
                        let b_fin = bind_lams(
                            builder,
                            &[("nb", two), ("sb", pos_type), ("eb_", bi)],
                            |builder| {
                                builder.apps(
                                    builder.c0(ep_fin),
                                    &[
                                        two_xor(builder, builder.var("na"), builder.var("nb")),
                                        builder.app2(
                                            arith.pos_mul,
                                            builder.var("sa"),
                                            builder.var("sb"),
                                        ),
                                        builder.app2(
                                            arith.bin_add,
                                            builder.var("ea_"),
                                            builder.var("eb_"),
                                        ),
                                    ],
                                )
                            },
                        );
                        builder.apps(
                            eprec,
                            &[
                                mep,
                                builder.c0(ep_nan),
                                b_inf,
                                b_zero,
                                b_fin,
                                builder.var("lb"),
                            ],
                        )
                    },
                )
            };
            bind_lams(
                builder,
                &[("fmt", ft), ("a", meaning_type), ("b_", meaning_type)],
                |builder| {
                    let ea = builder.app2(meaning_to_ep, builder.var("fmt"), builder.var("a"));
                    let eb = builder.app2(meaning_to_ep, builder.var("fmt"), builder.var("b_"));
                    let comb = bind_lams(builder, &[("la", ep), ("lb", ep)], |builder| {
                        let mep = builder.lam("_", ep, |_| ep);
                        builder.apps(
                            eprec,
                            &[
                                mep,
                                builder.c0(ep_nan),
                                build_a_inf(builder, mep),
                                build_a_zero(builder, mep),
                                build_a_fin(builder, mep),
                                builder.var("la"),
                            ],
                        )
                    });
                    builder.apps(comb, &[ea, eb])
                },
            )
        },
    )?;

    // 19. ieee_add : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_add = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type)),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        builder.lam("b_", meaning_type, |builder| {
                            builder.apps(
                                builder.c0(ieee_add_ep),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.app2(
                                        meaning_to_ep,
                                        builder.var("fmt"),
                                        builder.var("a"),
                                    ),
                                    builder.var("b_"),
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
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type)),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        builder.lam("b_", meaning_type, |builder| {
                            builder.apps(
                                builder.c0(ieee_add),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.var("a"),
                                    builder.app1(basic.ieee_negate, builder.var("b_")),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 21. ieee_mul : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    #[rustfmt::skip]
    let ieee_mul = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type)),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let ep = builder.c0(ep_ty);
            let eprec = builder.c_level(ep_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        builder.lam("b_", meaning_type, |builder| {
                            let mep = builder.lam("_", ep, |_| meaning_type);
                            let cm = builder.lam("_", two, |_| meaning_type);
                            let c_inf = builder.lam("n", two, |builder| {
                                builder.case_two(
                                    cm,
                                    builder.c0(ieee.ieee_pos_inf),
                                    builder.c0(ieee.ieee_neg_inf),
                                    builder.var("n"),
                                )
                            });
                            let c_zero = builder.lam("n", two, |builder| {
                                builder.case_two(
                                    cm,
                                    builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                                    builder.c0(ieee.ieee_neg_zero),
                                    builder.var("n"),
                                )
                            });
                            let c_fin = builder.lam("n", two, |builder| {
                                builder.lam("s", pos_type, |builder| {
                                    builder.lam("e", bi, |builder| {
                                        builder.apps(
                                            builder.c0(ieee_round_dyadic),
                                            &[
                                                builder.var("fmt"),
                                                builder.var("dir"),
                                                builder.var("n"),
                                                builder.var("s"),
                                                builder.var("e"),
                                                builder.two_zero(),
                                            ],
                                        )
                                    })
                                })
                            });
                            builder.apps(
                                eprec,
                                &[
                                    mep,
                                    builder.c0(ieee.ieee_nan),
                                    c_inf,
                                    c_zero,
                                    c_fin,
                                    builder.apps(
                                        builder.c0(exact_mul_ep),
                                        &[builder.var("fmt"), builder.var("a"), builder.var("b_")],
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
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(
                ft,
                builder.arrow(
                    dt,
                    builder.arrow(
                        meaning_type,
                        builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type)),
                    ),
                ),
            )
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        builder.lam("b_", meaning_type, |builder| {
                            builder.lam("c", meaning_type, |builder| {
                                builder.apps(
                                    builder.c0(ieee_add_ep),
                                    &[
                                        builder.var("fmt"),
                                        builder.var("dir"),
                                        builder.apps(
                                            builder.c0(exact_mul_ep),
                                            &[
                                                builder.var("fmt"),
                                                builder.var("a"),
                                                builder.var("b_"),
                                            ],
                                        ),
                                        builder.var("c"),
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
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let bi = builder.c0(bin.bin_int);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(ft, builder.arrow(dt, builder.arrow(bi, meaning_type)))
        },
        |builder| {
            let ft = builder.c0(fmt_ty);
            let dt = builder.c0(dir_ty);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("n", bi, |builder| {
                        let mb = builder.lam("_", bi, |_| meaning_type);
                        let bz = builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero));
                        let bp = builder.lam("a", pos_type, |builder| {
                            builder.apps(
                                builder.c0(ieee_round_dyadic),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.two_zero(),
                                    builder.var("a"),
                                    builder.c0(bin.bin_zero),
                                    builder.two_zero(),
                                ],
                            )
                        });
                        let bn = builder.lam("a", pos_type, |builder| {
                            builder.apps(
                                builder.c0(ieee_round_dyadic),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.two_one(),
                                    builder.var("a"),
                                    builder.c0(bin.bin_zero),
                                    builder.two_zero(),
                                ],
                            )
                        });
                        builder.apps(brec, &[mb, bz, bp, bn, builder.var("n")])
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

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
    #[rustfmt::skip]
    let div_shift = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            builder.arrow(ft, builder.arrow(pos_type, builder.arrow(pos_type, pos_type)))
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let frec = builder.c_level(ia.fmt_rec, 0);
            let drec = builder.c_level(ia.dec_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag1", pos_type, |builder| {
                    builder.lam("mag2", pos_type, |builder| {
                        let base_k = builder.apps(
                            frec,
                            &[
                                builder.lam("_", ft, |_| pos_type),
                                pos_lit(builder, bin, 25),
                                pos_lit(builder, bin, 54),
                                builder.var("fmt"),
                            ],
                        );
                        let md = builder.lam("_", dec, |_| pos_type);
                        let br1 = builder.lam("s1", pos_type, |builder| {
                            builder.lam("_e1", bi, |builder| {
                                let br2 = builder.lam("s2", pos_type, |builder| {
                                    builder.lam("_e2", bi, |builder| {
                                        let bl1 = builder.app1(ia.pos_bit_len, builder.var("s1"));
                                        let bl2 = builder.app1(ia.pos_bit_len, builder.var("s2"));
                                        let bk = builder.shift(base_k, 0, 4);
                                        let diff = builder.app2(arith.pos_sub_int, bl2, bl1);
                                        builder.apps(
                                            brec,
                                            &[
                                                builder.lam("_", bi, |_| pos_type),
                                                bk,
                                                builder.lam("d", pos_type, |builder| {
                                                    builder.app2(
                                                        arith.pos_add,
                                                        builder.shift(bk, 0, 1),
                                                        builder.var("d"),
                                                    )
                                                }),
                                                builder.lam("_", pos_type, |builder| builder.shift(bk, 0, 1)),
                                                diff,
                                            ],
                                        )
                                    })
                                });
                                builder.apps(
                                    drec,
                                    &[md, br2, builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag2"))],
                                )
                            })
                        });
                        builder.apps(
                            drec,
                            &[md, br1, builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag1"))],
                        )
                    })
                })
            })
        },
    )?;

    let div_num = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            builder.arrow(
                ft,
                builder.arrow(pos_type, builder.arrow(pos_type, pos_type)),
            )
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let drec = builder.c_level(ia.dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag1", pos_type, |builder| {
                    builder.lam("mag2", pos_type, |builder| {
                        let md = builder.lam("_", dec, |_| pos_type);
                        let br = builder.lam("s1", pos_type, |builder| {
                            builder.lam("_e1", bi, |builder| {
                                let count_term = builder.apps(
                                    builder.c0(div_shift),
                                    &[builder.var("fmt"), builder.var("mag1"), builder.var("mag2")],
                                );
                                builder.app2(
                                    basic.prepend_zeros,
                                    builder.app1(ia.pos_to_count, count_term),
                                    builder.var("s1"),
                                )
                            })
                        });
                        builder.apps(
                            drec,
                            &[
                                md,
                                br,
                                builder.app2(
                                    ia.ieee_decode,
                                    builder.var("fmt"),
                                    builder.var("mag1"),
                                ),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    let div_den = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(ia.fmt_ty),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let drec = builder.c_level(ia.dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag2", pos_type, |builder| {
                    let md = builder.lam("_", dec, |_| pos_type);
                    let br = builder.lam("s2", pos_type, |builder| {
                        builder.lam("_e2", bi, |builder| builder.var("s2"))
                    });
                    builder.apps(
                        drec,
                        &[
                            md,
                            br,
                            builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag2")),
                        ],
                    )
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let div_exp = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            builder.arrow(ft, builder.arrow(pos_type, builder.arrow(pos_type, bi)))
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let drec = builder.c_level(ia.dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag1", pos_type, |builder| {
                    builder.lam("mag2", pos_type, |builder| {
                        let md = builder.lam("_", dec, |_| bi);
                        let br1 = builder.lam("_s1", pos_type, |builder| {
                            builder.lam("e1", bi, |builder| {
                                let br2 = builder.lam("_s2", pos_type, |builder| {
                                    builder.lam("e2", bi, |builder| {
                                        let count_term = builder.apps(
                                            builder.c0(div_shift),
                                            &[builder.var("fmt"), builder.var("mag1"), builder.var("mag2")],
                                        );
                                        builder.app2(
                                            arith.bin_sub,
                                            builder.app2(arith.bin_sub, builder.var("e1"), builder.var("e2")),
                                            builder.app1(bin.bin_pos_ctor, count_term),
                                        )
                                    })
                                });
                                builder.apps(
                                    drec,
                                    &[md, br2, builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag2"))],
                                )
                            })
                        });
                        builder.apps(
                            drec,
                            &[md, br1, builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag1"))],
                        )
                    })
                })
            })
        },
    )?;

    // 2. Helpers: bin_is_odd, bin_half_even, sqrt_shift, sqrt_rad, sqrt_exp
    let pos_is_odd = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.two()),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let prec = builder.c_level(bin.pos_rec, 0);
            builder.lam("x", pos_type, |builder| {
                builder.apps(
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
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_is_odd = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_int), builder.two()),
        |builder| {
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                builder.apps(
                    brec,
                    &[
                        builder.lam("_", bi, |_| two),
                        builder.two_zero(),
                        builder.lam("a", pos_type, |builder| {
                            builder.app1(pos_is_odd, builder.var("a"))
                        }),
                        builder.lam("a", pos_type, |builder| {
                            builder.app1(pos_is_odd, builder.var("a"))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_half : BinInt -> BinInt  (exact floor(x/2) for even x: PX0 r -> r!)
    let bin_half = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_int), builder.c0(bin.bin_int)),
        |builder| {
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let pos_half = |builder: &Builder<'_>, ctor: u32, a: TermHandle| {
                builder.apps(
                    prec,
                    &[
                        builder.lam("_", pos_type, |_| bi),
                        builder.c0(bin.bin_zero),
                        builder.lam("r", pos_type, |builder| {
                            builder.lam("_ih", bi, |builder| builder.app1(ctor, builder.var("r")))
                        }),
                        builder.lam("r", pos_type, |builder| {
                            builder.lam("_ih", bi, |builder| builder.app1(ctor, builder.var("r")))
                        }),
                        a,
                    ],
                )
            };
            builder.lam("x", bi, |builder| {
                builder.apps(
                    brec,
                    &[
                        builder.lam("_", bi, |_| bi),
                        builder.c0(bin.bin_zero),
                        builder.lam("a", pos_type, |builder| {
                            pos_half(builder, bin.bin_pos_ctor, builder.var("a"))
                        }),
                        builder.lam("a", pos_type, |builder| {
                            pos_half(builder, bin.bin_neg_ctor, builder.var("a"))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // sqrt_shift : IeeeFormat -> BinPos -> BinPos
    //   target_bl = 50 (Fmt32) or 108 (Fmt64); need = target_bl - bl(sig) >= 26
    //   adjust +1 if parity(need) != parity(exp) so `exp - s_shift` is ALWAYS even!
    #[rustfmt::skip]
    let sqrt_shift = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(ia.fmt_ty),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let two = builder.two();
            let frec = builder.c_level(ia.fmt_rec, 0);
            let drec = builder.c_level(ia.dec_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag", pos_type, |builder| {
                    let target_bl = builder.apps(
                        frec,
                        &[
                            builder.lam("_", ft, |_| pos_type),
                            pos_lit(builder, bin, 50),
                            pos_lit(builder, bin, 108),
                            builder.var("fmt"),
                        ],
                    );
                    let md = builder.lam("_", dec, |_| pos_type);
                    let br = builder.lam("sig", pos_type, |builder| {
                        builder.lam("exp", bi, |builder| {
                            let bl = builder.app1(ia.pos_bit_len, builder.var("sig"));
                            let need_bi = builder.app2(arith.pos_sub_int, builder.shift(target_bl, 0, 2), bl);
                            let need = builder.apps(
                                brec,
                                &[
                                    builder.lam("_", bi, |_| pos_type),
                                    builder.c0(bin.pos_one),
                                    builder.lam("r", pos_type, |builder| builder.var("r")),
                                    builder.lam("_", pos_type, |builder| builder.c0(bin.pos_one)),
                                    need_bi,
                                ],
                            );
                            let adjust = builder.lam("nd", pos_type, |builder| {
                                let flip = two_xor(
                                    builder,
                                    builder.app1(pos_is_odd, builder.var("nd")),
                                    builder.app1(bin_is_odd, builder.var("exp")),
                                );
                                builder.case_two(
                                    builder.lam("_", two, |_| pos_type),
                                    builder.var("nd"),
                                    builder.app1(arith.pos_succ, builder.var("nd")),
                                    flip,
                                )
                            });
                            builder.apps(adjust, &[need])
                        })
                    });
                    builder.apps(
                        drec,
                        &[md, br, builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag"))],
                    )
                })
            })
        },
    )?;

    let sqrt_rad = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(ia.fmt_ty),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let drec = builder.c_level(ia.dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag", pos_type, |builder| {
                    let md = builder.lam("_", dec, |_| pos_type);
                    let br = builder.lam("sig", pos_type, |builder| {
                        builder.lam("_exp", bi, |builder| {
                            let sh =
                                builder.app2(sqrt_shift, builder.var("fmt"), builder.var("mag"));
                            builder.app2(
                                basic.prepend_zeros,
                                builder.app1(ia.pos_to_count, sh),
                                builder.var("sig"),
                            )
                        })
                    });
                    builder.apps(
                        drec,
                        &[
                            md,
                            br,
                            builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag")),
                        ],
                    )
                })
            })
        },
    )?;

    let sqrt_exp = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(ia.fmt_ty),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_int)),
            )
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let dec = builder.c0(ia.dec_ty);
            let drec = builder.c_level(ia.dec_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("mag", pos_type, |builder| {
                    let md = builder.lam("_", dec, |_| bi);
                    let br = builder.lam("_sig", pos_type, |builder| {
                        builder.lam("exp", bi, |builder| {
                            let sh =
                                builder.app2(sqrt_shift, builder.var("fmt"), builder.var("mag"));
                            builder.app1(
                                bin_half,
                                builder.app2(
                                    arith.bin_sub,
                                    builder.var("exp"),
                                    builder.app1(bin.bin_pos_ctor, sh),
                                ),
                            )
                        })
                    });
                    builder.apps(
                        drec,
                        &[
                            md,
                            br,
                            builder.app2(ia.ieee_decode, builder.var("fmt"), builder.var("mag")),
                        ],
                    )
                })
            })
        },
    )?;

    // 3. ieee_div_from_qr : IeeeFormat -> IeeeRoundDir -> Two -> BinInt -> BinDivRem -> IeeeMeaning
    #[rustfmt::skip]
    let ieee_div_from_qr = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let two = builder.two();
            let bi = builder.c0(bin.bin_int);
            let bdr = builder.c0(bds.bin_div_rem_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(ft, builder.arrow(dt, builder.arrow(two, builder.arrow(bi, builder.arrow(bdr, meaning_type)))))
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let two = builder.two();
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let bdr = builder.c0(bds.bin_div_rem_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let drrec = builder.c_level(bds.bin_div_rem_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("neg", two, |builder| {
                        builder.lam("exp_q", bi, |builder| {
                            builder.lam("dr", bdr, |builder| {
                                let mdr = builder.lam("_", bdr, |_| meaning_type);
                                let br = builder.lam("qb", bi, |builder| {
                                    builder.lam("rb", bi, |builder| {
                                        let r_nz = builder.apps(
                                            brec,
                                            &[
                                                builder.lam("_", bi, |_| two),
                                                builder.two_zero(),
                                                builder.lam("_", pos_type, |builder| builder.two_one()),
                                                builder.lam("_", pos_type, |builder| builder.two_one()),
                                                builder.var("rb"),
                                            ],
                                        );
                                        let mb = builder.lam("_", bi, |_| meaning_type);
                                        let bp = builder.lam("q", pos_type, |builder| {
                                            builder.apps(
                                                builder.c0(ia.ieee_round_dyadic),
                                                &[
                                                    builder.var("fmt"),
                                                    builder.var("dir"),
                                                    builder.var("neg"),
                                                    builder.var("q"),
                                                    builder.var("exp_q"),
                                                    builder.shift(r_nz, 0, 1),
                                                ],
                                            )
                                        });
                                        builder.apps(
                                            brec,
                                            &[
                                                mb,
                                                builder.c0(ieee.ieee_nan),
                                                bp,
                                                builder.lam("_", pos_type, |builder| builder.c0(ieee.ieee_nan)),
                                                builder.var("qb"),
                                            ],
                                        )
                                    })
                                });
                                builder.apps(drrec, &[mdr, br, builder.var("dr")])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 4. ieee_div : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    #[rustfmt::skip]
    let ieee_div = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(ft, builder.arrow(dt, builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type))))
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let signed_inf = |builder: &Builder<'_>, neg: TermHandle| {
                builder.case_two(
                    builder.lam("_", two, |_| meaning_type),
                    builder.c0(ieee.ieee_pos_inf),
                    builder.c0(ieee.ieee_neg_inf),
                    neg,
                )
            };
            let signed_zero = |builder: &Builder<'_>, neg: TermHandle| {
                builder.case_two(
                    builder.lam("_", two, |_| meaning_type),
                    builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                    builder.c0(ieee.ieee_neg_zero),
                    neg,
                )
            };
            let div_mag = |builder: &Builder<'_>, neg: TermHandle, mag1: TermHandle, mag2: TermHandle| {
                builder.apps(
                    builder.c0(ieee_div_from_qr),
                    &[
                        builder.var("fmt"),
                        builder.var("dir"),
                        neg,
                        builder.apps(builder.c0(div_exp), &[builder.var("fmt"), mag1, mag2]),
                        builder.app2(
                            bds.pos_div_rem,
                            builder.apps(builder.c0(div_num), &[builder.var("fmt"), mag1, mag2]),
                            builder.app2(div_den, builder.var("fmt"), mag2),
                        ),
                    ],
                )
            };
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        builder.lam("b_", meaning_type, |builder| {
                            let mi = builder.lam("_", meaning_type, |_| meaning_type);
                            let a_inf = |builder: &Builder<'_>, na: TermHandle| {
                                let r_fin = builder.lam("qb", bi, |builder| {
                                    let na1 = builder.shift(na, 0, 1);
                                    builder.apps(
                                        brec,
                                        &[
                                            builder.lam("_", bi, |_| meaning_type),
                                            signed_inf(builder, na1),
                                            builder.lam("_", pos_type, |builder| signed_inf(builder, builder.shift(na1, 0, 1))),
                                            builder.lam("_", pos_type, |builder| {
                                                signed_inf(builder, two_not(builder, builder.shift(na1, 0, 1)))
                                            }),
                                            builder.var("qb"),
                                        ],
                                    )
                                });
                                builder.apps(
                                    irec,
                                    &[
                                        mi,
                                        builder.c0(ieee.ieee_nan),
                                        builder.c0(ieee.ieee_nan),
                                        builder.c0(ieee.ieee_nan),
                                        signed_inf(builder, two_not(builder, na)),
                                        r_fin,
                                        builder.var("b_"),
                                    ],
                                )
                            };
                            let a_zero = |builder: &Builder<'_>, na: TermHandle| {
                                let r_fin = builder.lam("qb", bi, |builder| {
                                    let na1 = builder.shift(na, 0, 1);
                                    builder.apps(
                                        brec,
                                        &[
                                            builder.lam("_", bi, |_| meaning_type),
                                            builder.c0(ieee.ieee_nan),
                                            builder.lam("_", pos_type, |builder| signed_zero(builder, builder.shift(na1, 0, 1))),
                                            builder.lam("_", pos_type, |builder| {
                                                signed_zero(builder, two_not(builder, builder.shift(na1, 0, 1)))
                                            }),
                                            builder.var("qb"),
                                        ],
                                    )
                                });
                                builder.apps(
                                    irec,
                                    &[
                                        mi,
                                        builder.c0(ieee.ieee_nan),
                                        signed_zero(builder, two_not(builder, na)),
                                        signed_zero(builder, na),
                                        builder.c0(ieee.ieee_nan),
                                        r_fin,
                                        builder.var("b_"),
                                    ],
                                )
                            };
                            let a_nz = |builder: &Builder<'_>, na: TermHandle| {
                                builder.lam("mag1", pos_type, |builder| {
                                    let na1 = builder.shift(na, 0, 1);
                                    let r_fin = builder.lam("qb", bi, |builder| {
                                        let na2 = builder.shift(na1, 0, 1);
                                        builder.apps(
                                            brec,
                                            &[
                                                builder.lam("_", bi, |_| meaning_type),
                                                signed_inf(builder, na2),
                                                builder.lam("mag2", pos_type, |builder| {
                                                    div_mag(
                                                        builder,
                                                        builder.shift(na2, 0, 1),
                                                        builder.var("mag1"),
                                                        builder.var("mag2"),
                                                    )
                                                }),
                                                builder.lam("mag2", pos_type, |builder| {
                                                    div_mag(
                                                        builder,
                                                        two_not(builder, builder.shift(na2, 0, 1)),
                                                        builder.var("mag1"),
                                                        builder.var("mag2"),
                                                    )
                                                }),
                                                builder.var("qb"),
                                            ],
                                        )
                                    });
                                    builder.apps(
                                        irec,
                                        &[
                                            mi,
                                            builder.c0(ieee.ieee_nan),
                                            signed_zero(builder, two_not(builder, na1)),
                                            signed_zero(builder, na1),
                                            signed_inf(builder, two_not(builder, na1)),
                                            r_fin,
                                            builder.var("b_"),
                                        ],
                                    )
                                })
                            };
                            let a_fin = builder.lam("qa", bi, |builder| {
                                builder.apps(
                                    brec,
                                    &[
                                        builder.lam("_", bi, |_| meaning_type),
                                        a_zero(builder, builder.two_zero()),
                                        a_nz(builder, builder.two_zero()),
                                        a_nz(builder, builder.two_one()),
                                        builder.var("qa"),
                                    ],
                                )
                            });
                            builder.apps(
                                irec,
                                &[
                                    mi,
                                    builder.c0(ieee.ieee_nan),
                                    a_inf(builder, builder.two_one()),
                                    a_inf(builder, builder.two_zero()),
                                    a_zero(builder, builder.two_one()),
                                    a_fin,
                                    builder.var("a"),
                                ],
                            )
                        })
                    })
                })
            })
        },
    )?;

    // 5. ieee_div_fin_eq : pure-binary witness evaluation lemma for finite nonzero division!
    //    LHS is literally `ieee_div fmt dir (ieee_finite q1) (ieee_finite q2)` (zero unfolding on concrete inputs!).
    let bin_abs = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_int), builder.c0(bin.bin_int)),
        |builder| {
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                builder.apps(
                    brec,
                    &[
                        builder.lam("_", bi, |_| bi),
                        builder.c0(bin.bin_zero),
                        builder.lam("a", pos_type, |builder| {
                            builder.app1(bin.bin_pos_ctor, builder.var("a"))
                        }),
                        builder.lam("a", pos_type, |builder| {
                            builder.app1(bin.bin_pos_ctor, builder.var("a"))
                        }),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_is_neg = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_int), builder.two()),
        |builder| {
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", bi, |builder| {
                builder.apps(
                    brec,
                    &[
                        builder.lam("_", bi, |_| two),
                        builder.two_zero(),
                        builder.lam("_", pos_type, |builder| builder.two_zero()),
                        builder.lam("_", pos_type, |builder| builder.two_one()),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // Helper: BPos a = BPos b -> a = b; BZero = BPos a -> goal
    let bin_pos_inj = push_def(
        arena,
        declarations,
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            builder.pi("a", pos_type, |builder| {
                builder.pi("b_", pos_type, |builder| {
                    builder.arrow(
                        builder.id(
                            bi,
                            builder.app1(bin.bin_pos_ctor, builder.var("a")),
                            builder.app1(bin.bin_pos_ctor, builder.var("b_")),
                        ),
                        builder.id(pos_type, builder.var("a"), builder.var("b_")),
                    )
                })
            })
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let proj = builder.lam("z", bi, |builder| {
                builder.apps(
                    brec,
                    &[
                        builder.lam("_", bi, |_| pos_type),
                        builder.c0(bin.pos_one),
                        builder.lam("x", pos_type, |builder| builder.var("x")),
                        builder.lam("x", pos_type, |builder| builder.var("x")),
                        builder.var("z"),
                    ],
                )
            });
            builder.lam("a", pos_type, |builder| {
                builder.lam("b_", pos_type, |builder| {
                    builder.lam(
                        "h",
                        builder.id(
                            bi,
                            builder.app1(bin.bin_pos_ctor, builder.var("a")),
                            builder.app1(bin.bin_pos_ctor, builder.var("b_")),
                        ),
                        |builder| {
                            builder.cong(
                                bi,
                                pos_type,
                                proj,
                                builder.app1(bin.bin_pos_ctor, builder.var("a")),
                                builder.app1(bin.bin_pos_ctor, builder.var("b_")),
                                builder.var("h"),
                            )
                        },
                    )
                })
            })
        },
    )?;

    let ieee_div_fin_eq = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let params = [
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
            ];
            bind_pis(builder, &params, |builder| {
                let fmt = builder.var("fmt");
                let dir = builder.var("dir");
                let q1 = builder.var("q1");
                let q2 = builder.var("q2");
                let mag1 = builder.var("mag1");
                let mag2 = builder.var("mag2");
                let num = builder.var("num");
                let sig2 = builder.var("sig2");
                let quotient_term = builder.var("q");
                let remainder_term = builder.var("r");
                let exp_q = builder.var("exp_q");
                let neg = builder.var("neg");
                let goal = builder.id(
                    meaning_type,
                    builder.apps(
                        builder.c0(ieee_div),
                        &[
                            fmt,
                            dir,
                            builder.app1(ieee.ieee_finite, q1),
                            builder.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    builder.apps(
                        builder.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            neg,
                            exp_q,
                            builder.app2(
                                bds.bin_div_rem_mk,
                                builder.app1(bin.bin_pos_ctor, quotient_term),
                                remainder_term,
                            ),
                        ],
                    ),
                );
                let h1 = builder.id(
                    bi,
                    builder.app1(bin_abs, q1),
                    builder.app1(bin.bin_pos_ctor, mag1),
                );
                let h2 = builder.id(
                    bi,
                    builder.app1(bin_abs, q2),
                    builder.app1(bin.bin_pos_ctor, mag2),
                );
                let h3 = builder.id(
                    two,
                    two_xor(
                        builder,
                        builder.app1(bin_is_neg, q1),
                        builder.app1(bin_is_neg, q2),
                    ),
                    neg,
                );
                let h4 = builder.id(
                    pos_type,
                    builder.apps(builder.c0(div_num), &[fmt, mag1, mag2]),
                    num,
                );
                let h5 = builder.id(pos_type, builder.app2(div_den, fmt, mag2), sig2);
                let h6 = builder.id(
                    bi,
                    builder.apps(builder.c0(div_exp), &[fmt, mag1, mag2]),
                    exp_q,
                );
                let h7 = builder.id(
                    bi,
                    builder.app2(
                        arith.bin_add,
                        builder.app1(
                            bin.bin_pos_ctor,
                            builder.app2(arith.pos_mul, quotient_term, sig2),
                        ),
                        remainder_term,
                    ),
                    builder.app1(bin.bin_pos_ctor, num),
                );
                let h8 = builder.id(
                    two,
                    builder.app2(bin.bin_le, builder.c0(bin.bin_zero), remainder_term),
                    builder.two_one(),
                );
                let h9 = builder.id(
                    two,
                    builder.app2(
                        bin.bin_lt,
                        remainder_term,
                        builder.app1(bin.bin_pos_ctor, sig2),
                    ),
                    builder.two_one(),
                );
                fold_arrows(builder, &[h1, h2, h3, h4, h5, h6, h7, h8, h9], goal)
            })
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let bdr = builder.c0(bds.bin_div_rem_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let brec = builder.c_level(bin.bin_int_rec, 0);

            // Discriminate BZero = BPos x -> goal
            let disc_z_pos = |builder: &Builder<'_>,
                              x: TermHandle,
                              eq: TermHandle,
                              goal: TermHandle| {
                let mot = builder.lam("_z", bi, |builder| {
                    builder.lam(
                        "_p",
                        builder.id(bi, builder.c0(bin.bin_zero), builder.var("_z")),
                        |builder| {
                            let goal2 = builder.shift(goal, 0, 2);
                            builder.apps(
                                builder.c_level(bin.bin_int_rec, 1),
                                &[
                                    builder.lam("_", bi, |builder| builder.type_n(0)),
                                    builder.id(two, builder.two_zero(), builder.two_zero()),
                                    builder
                                        .lam("_", pos_type, |builder| builder.shift(goal2, 0, 1)),
                                    builder
                                        .lam("_", pos_type, |builder| builder.shift(goal2, 0, 1)),
                                    builder.var("_z"),
                                ],
                            )
                        },
                    )
                });
                builder.id_elim(
                    mot,
                    builder.refl(two, builder.two_zero()),
                    builder.app1(bin.bin_pos_ctor, x),
                    eq,
                )
            };

            // Core proof once `a1 = mag1`, `a2 = mag2`, and `neg_val = neg`!
            let prove_core = |builder: &Builder<'_>,
                              a1: TermHandle,
                              a2: TermHandle,
                              neg_val: TermHandle,
                              h1: TermHandle,
                              h2: TermHandle,
                              h3: TermHandle| {
                let fmt = builder.var("fmt");
                let dir = builder.var("dir");
                let mag1 = builder.var("mag1");
                let mag2 = builder.var("mag2");
                let num = builder.var("num");
                let sig2 = builder.var("sig2");
                let quotient_term = builder.var("q");
                let remainder_term = builder.var("r");
                let exp_q = builder.var("exp_q");
                let neg = builder.var("neg");
                let eq_a1 = builder.apps(builder.c0(bin_pos_inj), &[a1, mag1, h1]);
                let eq_a2 = builder.apps(builder.c0(bin_pos_inj), &[a2, mag2, h2]);
                let raw_t =
                    |builder: &Builder<'_>, ng: TermHandle, m1: TermHandle, m2: TermHandle| {
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                ng,
                                builder.apps(builder.c0(div_exp), &[fmt, m1, m2]),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder.apps(builder.c0(div_num), &[fmt, m1, m2]),
                                    builder.app2(div_den, fmt, m2),
                                ),
                            ],
                        )
                    };
                // 1. Rewrite a1 -> mag1, a2 -> mag2, neg_val -> neg
                let s1 = builder.cong(
                    pos_type,
                    meaning_type,
                    builder.lam("_w", pos_type, |builder| {
                        let fmt = builder.var("fmt");
                        let dir = builder.var("dir");
                        let a2_1 = builder.shift(a2, 0, 1);
                        let nv_1 = builder.shift(neg_val, 0, 1);
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                nv_1,
                                builder.apps(builder.c0(div_exp), &[fmt, builder.var("_w"), a2_1]),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder
                                        .apps(builder.c0(div_num), &[fmt, builder.var("_w"), a2_1]),
                                    builder.app2(div_den, fmt, a2_1),
                                ),
                            ],
                        )
                    }),
                    a1,
                    mag1,
                    eq_a1,
                );
                let s2 = builder.cong(
                    pos_type,
                    meaning_type,
                    builder.lam("_w", pos_type, |builder| {
                        let fmt = builder.var("fmt");
                        let dir = builder.var("dir");
                        let m1 = builder.var("mag1");
                        let nv_1 = builder.shift(neg_val, 0, 1);
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                nv_1,
                                builder.apps(builder.c0(div_exp), &[fmt, m1, builder.var("_w")]),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder
                                        .apps(builder.c0(div_num), &[fmt, m1, builder.var("_w")]),
                                    builder.app2(div_den, fmt, builder.var("_w")),
                                ),
                            ],
                        )
                    }),
                    a2,
                    mag2,
                    eq_a2,
                );
                let s3 = builder.cong(
                    two,
                    meaning_type,
                    builder.lam("_w", two, |builder| {
                        let fmt = builder.var("fmt");
                        let dir = builder.var("dir");
                        let m1 = builder.var("mag1");
                        let m2 = builder.var("mag2");
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                builder.var("_w"),
                                builder.apps(builder.c0(div_exp), &[fmt, m1, m2]),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder.apps(builder.c0(div_num), &[fmt, m1, m2]),
                                    builder.app2(div_den, fmt, m2),
                                ),
                            ],
                        )
                    }),
                    neg_val,
                    neg,
                    h3,
                );
                // 2. Rewrite div_exp -> exp_q, div_num -> num, div_den -> sig2
                let dn = builder.apps(builder.c0(div_num), &[fmt, mag1, mag2]);
                let dd = builder.app2(div_den, fmt, mag2);
                let de = builder.apps(builder.c0(div_exp), &[fmt, mag1, mag2]);
                let s4 = builder.cong(
                    bi,
                    meaning_type,
                    builder.lam("_w", bi, |builder| {
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("neg"),
                                builder.var("_w"),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder.shift(dn, 0, 1),
                                    builder.shift(dd, 0, 1),
                                ),
                            ],
                        )
                    }),
                    de,
                    exp_q,
                    builder.var("h6"),
                );
                let s5 = builder.cong(
                    pos_type,
                    meaning_type,
                    builder.lam("_w", pos_type, |builder| {
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("neg"),
                                builder.var("exp_q"),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder.var("_w"),
                                    builder.shift(dd, 0, 1),
                                ),
                            ],
                        )
                    }),
                    dn,
                    num,
                    builder.var("h4"),
                );
                let s6 = builder.cong(
                    pos_type,
                    meaning_type,
                    builder.lam("_w", pos_type, |builder| {
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("neg"),
                                builder.var("exp_q"),
                                builder.app2(
                                    bds.pos_div_rem,
                                    builder.var("num"),
                                    builder.var("_w"),
                                ),
                            ],
                        )
                    }),
                    dd,
                    sig2,
                    builder.var("h5"),
                );
                // 3. Rewrite pos_div_rem num sig2 -> MkBDR (BPos q) r via pos_div_rem_unique!
                let uniq = builder.apps(
                    builder.c0(bds.pos_div_rem_unique),
                    &[
                        num,
                        sig2,
                        quotient_term,
                        remainder_term,
                        builder.var("h7"),
                        builder.var("h8"),
                        builder.var("h9"),
                    ],
                );
                let s7 = builder.cong(
                    bdr,
                    meaning_type,
                    builder.lam("_w", bdr, |builder| {
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                builder.var("fmt"),
                                builder.var("dir"),
                                builder.var("neg"),
                                builder.var("exp_q"),
                                builder.var("_w"),
                            ],
                        )
                    }),
                    builder.app2(bds.pos_div_rem, num, sig2),
                    builder.app2(
                        bds.bin_div_rem_mk,
                        builder.app1(bin.bin_pos_ctor, quotient_term),
                        remainder_term,
                    ),
                    uniq,
                );
                builder.trans_chain(
                    meaning_type,
                    raw_t(builder, neg_val, a1, a2),
                    &[
                        (raw_t(builder, neg_val, mag1, a2), s1),
                        (raw_t(builder, neg_val, mag1, mag2), s2),
                        (raw_t(builder, neg, mag1, mag2), s3),
                        (
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[fmt, dir, neg, exp_q, builder.app2(bds.pos_div_rem, dn, dd)],
                            ),
                            s4,
                        ),
                        (
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[fmt, dir, neg, exp_q, builder.app2(bds.pos_div_rem, num, dd)],
                            ),
                            s5,
                        ),
                        (
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[
                                    fmt,
                                    dir,
                                    neg,
                                    exp_q,
                                    builder.app2(bds.pos_div_rem, num, sig2),
                                ],
                            ),
                            s6,
                        ),
                        (
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[
                                    fmt,
                                    dir,
                                    neg,
                                    exp_q,
                                    builder.app2(
                                        bds.bin_div_rem_mk,
                                        builder.app1(bin.bin_pos_ctor, quotient_term),
                                        remainder_term,
                                    ),
                                ],
                            ),
                            s7,
                        ),
                    ],
                )
            };

            let body_for = |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| {
                let fmt = builder.var("fmt");
                let dir = builder.var("dir");
                let mag1 = builder.var("mag1");
                let mag2 = builder.var("mag2");
                let num = builder.var("num");
                let sig2 = builder.var("sig2");
                let quotient_term = builder.var("q");
                let remainder_term = builder.var("r");
                let exp_q = builder.var("exp_q");
                let neg = builder.var("neg");
                let goal = builder.id(
                    meaning_type,
                    builder.apps(
                        builder.c0(ieee_div),
                        &[
                            fmt,
                            dir,
                            builder.app1(ieee.ieee_finite, q1),
                            builder.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    builder.apps(
                        builder.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            neg,
                            exp_q,
                            builder.app2(
                                bds.bin_div_rem_mk,
                                builder.app1(bin.bin_pos_ctor, quotient_term),
                                remainder_term,
                            ),
                        ],
                    ),
                );
                let h1 = builder.id(
                    bi,
                    builder.app1(bin_abs, q1),
                    builder.app1(bin.bin_pos_ctor, mag1),
                );
                let h2 = builder.id(
                    bi,
                    builder.app1(bin_abs, q2),
                    builder.app1(bin.bin_pos_ctor, mag2),
                );
                let h3 = builder.id(
                    two,
                    two_xor(
                        builder,
                        builder.app1(bin_is_neg, q1),
                        builder.app1(bin_is_neg, q2),
                    ),
                    neg,
                );
                let h4 = builder.id(
                    pos_type,
                    builder.apps(builder.c0(div_num), &[fmt, mag1, mag2]),
                    num,
                );
                let h5 = builder.id(pos_type, builder.app2(div_den, fmt, mag2), sig2);
                let h6 = builder.id(
                    bi,
                    builder.apps(builder.c0(div_exp), &[fmt, mag1, mag2]),
                    exp_q,
                );
                let h7 = builder.id(
                    bi,
                    builder.app2(
                        arith.bin_add,
                        builder.app1(
                            bin.bin_pos_ctor,
                            builder.app2(arith.pos_mul, quotient_term, sig2),
                        ),
                        remainder_term,
                    ),
                    builder.app1(bin.bin_pos_ctor, num),
                );
                let h8 = builder.id(
                    two,
                    builder.app2(bin.bin_le, builder.c0(bin.bin_zero), remainder_term),
                    builder.two_one(),
                );
                let h9 = builder.id(
                    two,
                    builder.app2(
                        bin.bin_lt,
                        remainder_term,
                        builder.app1(bin.bin_pos_ctor, sig2),
                    ),
                    builder.two_one(),
                );
                fold_arrows(builder, &[h1, h2, h3, h4, h5, h6, h7, h8, h9], goal)
            };

            let build_hyps = |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| {
                let fmt = builder.var("fmt");
                let mag1 = builder.var("mag1");
                let mag2 = builder.var("mag2");
                let num = builder.var("num");
                let sig2 = builder.var("sig2");
                let quotient_term = builder.var("q");
                let remainder_term = builder.var("r");
                let exp_q = builder.var("exp_q");
                let neg = builder.var("neg");
                [
                    (
                        "h1",
                        builder.id(
                            bi,
                            builder.app1(bin_abs, q1),
                            builder.app1(bin.bin_pos_ctor, mag1),
                        ),
                    ),
                    (
                        "h2",
                        builder.id(
                            bi,
                            builder.app1(bin_abs, q2),
                            builder.app1(bin.bin_pos_ctor, mag2),
                        ),
                    ),
                    (
                        "h3",
                        builder.id(
                            two,
                            two_xor(
                                builder,
                                builder.app1(bin_is_neg, q1),
                                builder.app1(bin_is_neg, q2),
                            ),
                            neg,
                        ),
                    ),
                    (
                        "h4",
                        builder.id(
                            pos_type,
                            builder.apps(builder.c0(div_num), &[fmt, mag1, mag2]),
                            num,
                        ),
                    ),
                    (
                        "h5",
                        builder.id(pos_type, builder.app2(div_den, fmt, mag2), sig2),
                    ),
                    (
                        "h6",
                        builder.id(
                            bi,
                            builder.apps(builder.c0(div_exp), &[fmt, mag1, mag2]),
                            exp_q,
                        ),
                    ),
                    (
                        "h7",
                        builder.id(
                            bi,
                            builder.app2(
                                arith.bin_add,
                                builder.app1(
                                    bin.bin_pos_ctor,
                                    builder.app2(arith.pos_mul, quotient_term, sig2),
                                ),
                                remainder_term,
                            ),
                            builder.app1(bin.bin_pos_ctor, num),
                        ),
                    ),
                    (
                        "h8",
                        builder.id(
                            two,
                            builder.app2(bin.bin_le, builder.c0(bin.bin_zero), remainder_term),
                            builder.two_one(),
                        ),
                    ),
                    (
                        "h9",
                        builder.id(
                            two,
                            builder.app2(
                                bin.bin_lt,
                                remainder_term,
                                builder.app1(bin.bin_pos_ctor, sig2),
                            ),
                            builder.two_one(),
                        ),
                    ),
                ]
            };

            let goal_for = |builder: &Builder<'_>, q1: TermHandle, q2: TermHandle| {
                builder.id(
                    meaning_type,
                    builder.apps(
                        builder.c0(ieee_div),
                        &[
                            builder.var("fmt"),
                            builder.var("dir"),
                            builder.app1(ieee.ieee_finite, q1),
                            builder.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    builder.apps(
                        builder.c0(ieee_div_from_qr),
                        &[
                            builder.var("fmt"),
                            builder.var("dir"),
                            builder.var("neg"),
                            builder.var("exp_q"),
                            builder.app2(
                                bds.bin_div_rem_mk,
                                builder.app1(bin.bin_pos_ctor, builder.var("q")),
                                builder.var("r"),
                            ),
                        ],
                    ),
                )
            };

            let params = [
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
            ];
            bind_lams(builder, &params, |builder| {
                let m1 = builder.lam("q1_", bi, |builder| {
                    body_for(builder, builder.var("q1_"), builder.var("q2"))
                });
                let q1_z_hyps = build_hyps(builder, builder.c0(bin.bin_zero), builder.var("q2"));
                let q1_z = bind_lams_shifted(builder, &q1_z_hyps, 0, |builder| {
                    let goal = goal_for(builder, builder.c0(bin.bin_zero), builder.var("q2"));
                    disc_z_pos(builder, builder.var("mag1"), builder.var("h1"), goal)
                });
                let q1_nz = |builder: &Builder<'_>, q1_neg: bool| {
                    let ctor1 = if q1_neg {
                        bin.bin_neg_ctor
                    } else {
                        bin.bin_pos_ctor
                    };
                    builder.lam("a1", pos_type, |builder| {
                        let m2 = builder.lam("q2_", bi, |builder| {
                            body_for(
                                builder,
                                builder.app1(ctor1, builder.var("a1")),
                                builder.var("q2_"),
                            )
                        });
                        let q2_z_hyps = build_hyps(
                            builder,
                            builder.app1(ctor1, builder.var("a1")),
                            builder.c0(bin.bin_zero),
                        );
                        let q2_z = bind_lams_shifted(builder, &q2_z_hyps, 0, |builder| {
                            let goal = goal_for(
                                builder,
                                builder.app1(ctor1, builder.var("a1")),
                                builder.c0(bin.bin_zero),
                            );
                            disc_z_pos(builder, builder.var("mag2"), builder.var("h2"), goal)
                        });
                        let q2_nz = |builder: &Builder<'_>, q2_neg: bool| {
                            let ctor2 = if q2_neg {
                                bin.bin_neg_ctor
                            } else {
                                bin.bin_pos_ctor
                            };
                            builder.lam("a2", pos_type, |builder| {
                                let neg_lit = if q1_neg != q2_neg {
                                    builder.two_one()
                                } else {
                                    builder.two_zero()
                                };
                                let nz_hyps = build_hyps(
                                    builder,
                                    builder.app1(ctor1, builder.var("a1")),
                                    builder.app1(ctor2, builder.var("a2")),
                                );
                                bind_lams_shifted(builder, &nz_hyps, 0, |builder| {
                                    prove_core(
                                        builder,
                                        builder.var("a1"),
                                        builder.var("a2"),
                                        neg_lit,
                                        builder.var("h1"),
                                        builder.var("h2"),
                                        builder.var("h3"),
                                    )
                                })
                            })
                        };
                        builder.apps(
                            brec,
                            &[
                                m2,
                                q2_z,
                                q2_nz(builder, false),
                                q2_nz(builder, true),
                                builder.var("q2"),
                            ],
                        )
                    })
                };
                builder.apps(
                    brec,
                    &[
                        m1,
                        q1_z,
                        q1_nz(builder, false),
                        q1_nz(builder, true),
                        builder.var("q1"),
                    ],
                )
            })
        },
    )?;

    // 6. ieee_sqrt : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning
    #[rustfmt::skip]
    let ieee_sqrt = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(ft, builder.arrow(dt, builder.arrow(meaning_type, meaning_type)))
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("fmt", ft, |builder| {
                builder.lam("dir", dt, |builder| {
                    builder.lam("a", meaning_type, |builder| {
                        let mi = builder.lam("_", meaning_type, |_| meaning_type);
                        let c_fin = builder.lam("qa", bi, |builder| {
                            builder.apps(
                                brec,
                                &[
                                    builder.lam("_", bi, |_| meaning_type),
                                    builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                                    builder.lam("mag", pos_type, |builder| {
                                        builder.apps(
                                            builder.c0(ieee_div_from_qr),
                                            &[
                                                builder.var("fmt"),
                                                builder.var("dir"),
                                                builder.two_zero(),
                                                builder.app2(sqrt_exp, builder.var("fmt"), builder.var("mag")),
                                                builder.app1(
                                                    bds.pos_isqrt_rem,
                                                    builder.app2(sqrt_rad, builder.var("fmt"), builder.var("mag")),
                                                ),
                                            ],
                                        )
                                    }),
                                    builder.lam("_", pos_type, |builder| builder.c0(ieee.ieee_nan)),
                                    builder.var("qa"),
                                ],
                            )
                        });
                        builder.apps(
                            irec,
                            &[
                                mi,
                                builder.c0(ieee.ieee_nan),
                                builder.c0(ieee.ieee_nan),
                                builder.c0(ieee.ieee_pos_inf),
                                builder.c0(ieee.ieee_neg_zero),
                                c_fin,
                                builder.var("a"),
                            ],
                        )
                    })
                })
            })
        },
    )?;

    // 7. ieee_sqrt_fin_eq : pure-binary witness evaluation lemma for positive finite sqrt!
    //    LHS is literally `ieee_sqrt fmt dir (ieee_finite (BPos mag))`!
    let ieee_sqrt_fin_eq = push_def(
        arena,
        declarations,
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let params = [
                ("fmt", ft),
                ("dir", dt),
                ("mag", pos_type),
                ("rad", pos_type),
                ("s", pos_type),
                ("r", bi),
                ("half_exp", bi),
            ];
            bind_pis(builder, &params, |builder| {
                let fmt = builder.var("fmt");
                let dir = builder.var("dir");
                let mag = builder.var("mag");
                let rad = builder.var("rad");
                let root_term = builder.var("s");
                let remainder_term = builder.var("r");
                let half_exp = builder.var("half_exp");
                let goal = builder.id(
                    meaning_type,
                    builder.apps(
                        builder.c0(ieee_sqrt),
                        &[
                            fmt,
                            dir,
                            builder.app1(ieee.ieee_finite, builder.app1(bin.bin_pos_ctor, mag)),
                        ],
                    ),
                    builder.apps(
                        builder.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            builder.two_zero(),
                            half_exp,
                            builder.app2(
                                bds.bin_div_rem_mk,
                                builder.app1(bin.bin_pos_ctor, root_term),
                                remainder_term,
                            ),
                        ],
                    ),
                );
                let h1 = builder.id(pos_type, builder.app2(sqrt_rad, fmt, mag), rad);
                let h2 = builder.id(bi, builder.app2(sqrt_exp, fmt, mag), half_exp);
                let h3 = builder.id(
                    bi,
                    builder.app2(
                        arith.bin_add,
                        builder.app1(
                            bin.bin_pos_ctor,
                            builder.app2(arith.pos_mul, root_term, root_term),
                        ),
                        remainder_term,
                    ),
                    builder.app1(bin.bin_pos_ctor, rad),
                );
                let h4 = builder.id(
                    two,
                    builder.app2(bin.bin_le, builder.c0(bin.bin_zero), remainder_term),
                    builder.two_one(),
                );
                let h5 = builder.id(
                    two,
                    builder.app2(
                        bin.bin_le,
                        remainder_term,
                        builder.app1(bin.bin_pos_ctor, builder.app1(bin.pos_x0, root_term)),
                    ),
                    builder.two_one(),
                );
                fold_arrows(builder, &[h1, h2, h3, h4, h5], goal)
            })
        },
        |builder| {
            let ft = builder.c0(ia.fmt_ty);
            let dt = builder.c0(ia.dir_ty);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let bdr = builder.c0(bds.bin_div_rem_ty);
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let params = [
                ("fmt", ft),
                ("dir", dt),
                ("mag", pos_type),
                ("rad", pos_type),
                ("s", pos_type),
                ("r", bi),
                ("half_exp", bi),
            ];
            bind_lams(builder, &params, |builder| {
                let fmt = builder.var("fmt");
                let mag = builder.var("mag");
                let rad = builder.var("rad");
                let root_term = builder.var("s");
                let remainder_term = builder.var("r");
                let half_exp = builder.var("half_exp");
                let hyps = [
                    (
                        "h1",
                        builder.id(pos_type, builder.app2(sqrt_rad, fmt, mag), rad),
                    ),
                    (
                        "h2",
                        builder.id(bi, builder.app2(sqrt_exp, fmt, mag), half_exp),
                    ),
                    (
                        "h3",
                        builder.id(
                            bi,
                            builder.app2(
                                arith.bin_add,
                                builder.app1(
                                    bin.bin_pos_ctor,
                                    builder.app2(arith.pos_mul, root_term, root_term),
                                ),
                                remainder_term,
                            ),
                            builder.app1(bin.bin_pos_ctor, rad),
                        ),
                    ),
                    (
                        "h4",
                        builder.id(
                            two,
                            builder.app2(bin.bin_le, builder.c0(bin.bin_zero), remainder_term),
                            builder.two_one(),
                        ),
                    ),
                    (
                        "h5",
                        builder.id(
                            two,
                            builder.app2(
                                bin.bin_le,
                                remainder_term,
                                builder.app1(bin.bin_pos_ctor, builder.app1(bin.pos_x0, root_term)),
                            ),
                            builder.two_one(),
                        ),
                    ),
                ];
                bind_lams_shifted(builder, &hyps, 0, |builder| {
                    let fmt = builder.var("fmt");
                    let dir = builder.var("dir");
                    let mag = builder.var("mag");
                    let rad = builder.var("rad");
                    let root_term = builder.var("s");
                    let remainder_term = builder.var("r");
                    let half_exp = builder.var("half_exp");
                    let sr = builder.app2(sqrt_rad, fmt, mag);
                    let se = builder.app2(sqrt_exp, fmt, mag);
                    let p1 = builder.cong(
                        bi,
                        meaning_type,
                        builder.lam("_w", bi, |builder| {
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.two_zero(),
                                    builder.var("_w"),
                                    builder.app1(bds.pos_isqrt_rem, builder.shift(sr, 0, 1)),
                                ],
                            )
                        }),
                        se,
                        half_exp,
                        builder.var("h2"),
                    );
                    let p2 = builder.cong(
                        pos_type,
                        meaning_type,
                        builder.lam("_w", pos_type, |builder| {
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.two_zero(),
                                    builder.var("half_exp"),
                                    builder.app1(bds.pos_isqrt_rem, builder.var("_w")),
                                ],
                            )
                        }),
                        sr,
                        rad,
                        builder.var("h1"),
                    );
                    let uniq = builder.apps(
                        builder.c0(bds.pos_isqrt_rem_unique),
                        &[
                            rad,
                            root_term,
                            remainder_term,
                            builder.var("h3"),
                            builder.var("h4"),
                            builder.var("h5"),
                        ],
                    );
                    let p3 = builder.cong(
                        bdr,
                        meaning_type,
                        builder.lam("_w", bdr, |builder| {
                            builder.apps(
                                builder.c0(ieee_div_from_qr),
                                &[
                                    builder.var("fmt"),
                                    builder.var("dir"),
                                    builder.two_zero(),
                                    builder.var("half_exp"),
                                    builder.var("_w"),
                                ],
                            )
                        }),
                        builder.app1(bds.pos_isqrt_rem, rad),
                        builder.app2(
                            bds.bin_div_rem_mk,
                            builder.app1(bin.bin_pos_ctor, root_term),
                            remainder_term,
                        ),
                        uniq,
                    );
                    builder.trans_chain(
                        meaning_type,
                        builder.apps(
                            builder.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                builder.two_zero(),
                                se,
                                builder.app1(bds.pos_isqrt_rem, sr),
                            ],
                        ),
                        &[
                            (
                                builder.apps(
                                    builder.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        builder.two_zero(),
                                        half_exp,
                                        builder.app1(bds.pos_isqrt_rem, sr),
                                    ],
                                ),
                                p1,
                            ),
                            (
                                builder.apps(
                                    builder.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        builder.two_zero(),
                                        half_exp,
                                        builder.app1(bds.pos_isqrt_rem, rad),
                                    ],
                                ),
                                p2,
                            ),
                            (
                                builder.apps(
                                    builder.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        builder.two_zero(),
                                        half_exp,
                                        builder.app2(
                                            bds.bin_div_rem_mk,
                                            builder.app1(bin.bin_pos_ctor, root_term),
                                            remainder_term,
                                        ),
                                    ],
                                ),
                                p3,
                            ),
                        ],
                    )
                })
            })
        },
    )?;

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

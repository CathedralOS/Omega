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
    let div_shift = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            b.arrow(ft, b.arrow(p, b.arrow(p, p)))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let frec = b.c_level(ia.fmt_rec, 0);
            let drec = b.c_level(ia.dec_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag1", p, |b| {
                    b.lam("mag2", p, |b| {
                        let base_k = b.apps(
                            frec,
                            &[
                                b.lam("_", ft, |_| p),
                                pos_lit(b, bin, 25),
                                pos_lit(b, bin, 54),
                                b.var("fmt"),
                            ],
                        );
                        let md = b.lam("_", dec, |_| p);
                        let br1 = b.lam("s1", p, |b| {
                            b.lam("_e1", bi, |b| {
                                let br2 = b.lam("s2", p, |b| {
                                    b.lam("_e2", bi, |b| {
                                        let bl1 = b.app1(ia.pos_bit_len, b.var("s1"));
                                        let bl2 = b.app1(ia.pos_bit_len, b.var("s2"));
                                        let bk = b.shift(base_k, 0, 4);
                                        let diff = b.app2(arith.pos_sub_int, bl2, bl1);
                                        b.apps(
                                            brec,
                                            &[
                                                b.lam("_", bi, |_| p),
                                                bk,
                                                b.lam("d", p, |b| {
                                                    b.app2(
                                                        arith.pos_add,
                                                        b.shift(bk, 0, 1),
                                                        b.var("d"),
                                                    )
                                                }),
                                                b.lam("_", p, |b| b.shift(bk, 0, 1)),
                                                diff,
                                            ],
                                        )
                                    })
                                });
                                b.apps(
                                    drec,
                                    &[md, br2, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag2"))],
                                )
                            })
                        });
                        b.apps(
                            drec,
                            &[md, br1, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag1"))],
                        )
                    })
                })
            })
        },
    )?;

    let div_num = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            b.arrow(ft, b.arrow(p, b.arrow(p, p)))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let drec = b.c_level(ia.dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag1", p, |b| {
                    b.lam("mag2", p, |b| {
                        let md = b.lam("_", dec, |_| p);
                        let br = b.lam("s1", p, |b| {
                            b.lam("_e1", bi, |b| {
                                let k = b.apps(
                                    b.c0(div_shift),
                                    &[b.var("fmt"), b.var("mag1"), b.var("mag2")],
                                );
                                b.app2(basic.prepend_zeros, b.app1(ia.pos_to_count, k), b.var("s1"))
                            })
                        });
                        b.apps(
                            drec,
                            &[md, br, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag1"))],
                        )
                    })
                })
            })
        },
    )?;

    let div_den = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ia.fmt_ty),
                b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
            )
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let drec = b.c_level(ia.dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag2", p, |b| {
                    let md = b.lam("_", dec, |_| p);
                    let br = b.lam("s2", p, |b| b.lam("_e2", bi, |b| b.var("s2")));
                    b.apps(
                        drec,
                        &[md, br, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag2"))],
                    )
                })
            })
        },
    )?;

    let div_exp = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            b.arrow(ft, b.arrow(p, b.arrow(p, bi)))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let drec = b.c_level(ia.dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag1", p, |b| {
                    b.lam("mag2", p, |b| {
                        let md = b.lam("_", dec, |_| bi);
                        let br1 = b.lam("_s1", p, |b| {
                            b.lam("e1", bi, |b| {
                                let br2 = b.lam("_s2", p, |b| {
                                    b.lam("e2", bi, |b| {
                                        let k = b.apps(
                                            b.c0(div_shift),
                                            &[b.var("fmt"), b.var("mag1"), b.var("mag2")],
                                        );
                                        b.app2(
                                            arith.bin_sub,
                                            b.app2(arith.bin_sub, b.var("e1"), b.var("e2")),
                                            b.app1(bin.bin_pos_ctor, k),
                                        )
                                    })
                                });
                                b.apps(
                                    drec,
                                    &[md, br2, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag2"))],
                                )
                            })
                        });
                        b.apps(
                            drec,
                            &[md, br1, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag1"))],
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
        |b| b.arrow(b.c0(bin.bin_pos), b.two()),
        |b| {
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let prec = b.c_level(bin.pos_rec, 0);
            b.lam("x", p, |b| {
                b.apps(
                    prec,
                    &[
                        b.lam("_", p, |_| two),
                        b.two_one(),
                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_is_odd = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_int), b.two()),
        |b| {
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", bi, |b| {
                b.apps(
                    brec,
                    &[
                        b.lam("_", bi, |_| two),
                        b.two_zero(),
                        b.lam("a", p, |b| b.app1(pos_is_odd, b.var("a"))),
                        b.lam("a", p, |b| b.app1(pos_is_odd, b.var("a"))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // bin_half : BinInt -> BinInt  (exact floor(x/2) for even x: PX0 r -> r!)
    let bin_half = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_int), b.c0(bin.bin_int)),
        |b| {
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let pos_half = |b: &Builder<'_>, ctor: u32, a: TermHandle| {
                b.apps(
                    prec,
                    &[
                        b.lam("_", p, |_| bi),
                        b.c0(bin.bin_zero),
                        b.lam("r", p, |b| b.lam("_ih", bi, |b| b.app1(ctor, b.var("r")))),
                        b.lam("r", p, |b| b.lam("_ih", bi, |b| b.app1(ctor, b.var("r")))),
                        a,
                    ],
                )
            };
            b.lam("x", bi, |b| {
                b.apps(
                    brec,
                    &[
                        b.lam("_", bi, |_| bi),
                        b.c0(bin.bin_zero),
                        b.lam("a", p, |b| pos_half(b, bin.bin_pos_ctor, b.var("a"))),
                        b.lam("a", p, |b| pos_half(b, bin.bin_neg_ctor, b.var("a"))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // sqrt_shift : IeeeFormat -> BinPos -> BinPos
    //   target_bl = 50 (Fmt32) or 108 (Fmt64); need = target_bl - bl(sig) >= 26
    //   adjust +1 if parity(need) != parity(exp) so `exp - s_shift` is ALWAYS even!
    let sqrt_shift = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ia.fmt_ty),
                b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
            )
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let two = b.two();
            let frec = b.c_level(ia.fmt_rec, 0);
            let drec = b.c_level(ia.dec_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag", p, |b| {
                    let target_bl = b.apps(
                        frec,
                        &[
                            b.lam("_", ft, |_| p),
                            pos_lit(b, bin, 50),
                            pos_lit(b, bin, 108),
                            b.var("fmt"),
                        ],
                    );
                    let md = b.lam("_", dec, |_| p);
                    let br = b.lam("sig", p, |b| {
                        b.lam("exp", bi, |b| {
                            let bl = b.app1(ia.pos_bit_len, b.var("sig"));
                            let need_bi = b.app2(arith.pos_sub_int, b.shift(target_bl, 0, 2), bl);
                            let need = b.apps(
                                brec,
                                &[
                                    b.lam("_", bi, |_| p),
                                    b.c0(bin.pos_one),
                                    b.lam("r", p, |b| b.var("r")),
                                    b.lam("_", p, |b| b.c0(bin.pos_one)),
                                    need_bi,
                                ],
                            );
                            let adjust = b.lam("nd", p, |b| {
                                let flip = two_xor(
                                    b,
                                    b.app1(pos_is_odd, b.var("nd")),
                                    b.app1(bin_is_odd, b.var("exp")),
                                );
                                b.case_two(
                                    b.lam("_", two, |_| p),
                                    b.var("nd"),
                                    b.app1(arith.pos_succ, b.var("nd")),
                                    flip,
                                )
                            });
                            b.apps(adjust, &[need])
                        })
                    });
                    b.apps(
                        drec,
                        &[md, br, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag"))],
                    )
                })
            })
        },
    )?;

    let sqrt_rad = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ia.fmt_ty),
                b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
            )
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let drec = b.c_level(ia.dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag", p, |b| {
                    let md = b.lam("_", dec, |_| p);
                    let br = b.lam("sig", p, |b| {
                        b.lam("_exp", bi, |b| {
                            let sh = b.app2(sqrt_shift, b.var("fmt"), b.var("mag"));
                            b.app2(
                                basic.prepend_zeros,
                                b.app1(ia.pos_to_count, sh),
                                b.var("sig"),
                            )
                        })
                    });
                    b.apps(
                        drec,
                        &[md, br, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag"))],
                    )
                })
            })
        },
    )?;

    let sqrt_exp = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(ia.fmt_ty),
                b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_int)),
            )
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let dec = b.c0(ia.dec_ty);
            let drec = b.c_level(ia.dec_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("mag", p, |b| {
                    let md = b.lam("_", dec, |_| bi);
                    let br = b.lam("_sig", p, |b| {
                        b.lam("exp", bi, |b| {
                            let sh = b.app2(sqrt_shift, b.var("fmt"), b.var("mag"));
                            b.app1(
                                bin_half,
                                b.app2(arith.bin_sub, b.var("exp"), b.app1(bin.bin_pos_ctor, sh)),
                            )
                        })
                    });
                    b.apps(
                        drec,
                        &[md, br, b.app2(ia.ieee_decode, b.var("fmt"), b.var("mag"))],
                    )
                })
            })
        },
    )?;

    // 3. ieee_div_from_qr : IeeeFormat -> IeeeRoundDir -> Two -> BinInt -> BinDivRem -> IeeeMeaning
    let ieee_div_from_qr = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let two = b.two();
            let bi = b.c0(bin.bin_int);
            let bdr = b.c0(bds.bin_div_rem_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(two, b.arrow(bi, b.arrow(bdr, m)))))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let two = b.two();
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let bdr = b.c0(bds.bin_div_rem_ty);
            let m = b.c0(ieee.ieee_meaning);
            let drrec = b.c_level(bds.bin_div_rem_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("neg", two, |b| {
                        b.lam("exp_q", bi, |b| {
                            b.lam("dr", bdr, |b| {
                                let mdr = b.lam("_", bdr, |_| m);
                                let br = b.lam("qb", bi, |b| {
                                    b.lam("rb", bi, |b| {
                                        let r_nz = b.apps(
                                            brec,
                                            &[
                                                b.lam("_", bi, |_| two),
                                                b.two_zero(),
                                                b.lam("_", p, |b| b.two_one()),
                                                b.lam("_", p, |b| b.two_one()),
                                                b.var("rb"),
                                            ],
                                        );
                                        let mb = b.lam("_", bi, |_| m);
                                        let bp = b.lam("q", p, |b| {
                                            b.apps(
                                                b.c0(ia.ieee_round_dyadic),
                                                &[
                                                    b.var("fmt"),
                                                    b.var("dir"),
                                                    b.var("neg"),
                                                    b.var("q"),
                                                    b.var("exp_q"),
                                                    b.shift(r_nz, 0, 1),
                                                ],
                                            )
                                        });
                                        b.apps(
                                            brec,
                                            &[
                                                mb,
                                                b.c0(ieee.ieee_nan),
                                                bp,
                                                b.lam("_", p, |b| b.c0(ieee.ieee_nan)),
                                                b.var("qb"),
                                            ],
                                        )
                                    })
                                });
                                b.apps(drrec, &[mdr, br, b.var("dr")])
                            })
                        })
                    })
                })
            })
        },
    )?;

    // 4. ieee_div : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning -> IeeeMeaning
    let ieee_div = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, b.arrow(m, m))))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let signed_inf = |b: &Builder<'_>, neg: TermHandle| {
                b.case_two(
                    b.lam("_", two, |_| m),
                    b.c0(ieee.ieee_pos_inf),
                    b.c0(ieee.ieee_neg_inf),
                    neg,
                )
            };
            let signed_zero = |b: &Builder<'_>, neg: TermHandle| {
                b.case_two(
                    b.lam("_", two, |_| m),
                    b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                    b.c0(ieee.ieee_neg_zero),
                    neg,
                )
            };
            let div_mag = |b: &Builder<'_>, neg: TermHandle, mag1: TermHandle, mag2: TermHandle| {
                b.apps(
                    b.c0(ieee_div_from_qr),
                    &[
                        b.var("fmt"),
                        b.var("dir"),
                        neg,
                        b.apps(b.c0(div_exp), &[b.var("fmt"), mag1, mag2]),
                        b.app2(
                            bds.pos_div_rem,
                            b.apps(b.c0(div_num), &[b.var("fmt"), mag1, mag2]),
                            b.app2(div_den, b.var("fmt"), mag2),
                        ),
                    ],
                )
            };
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        b.lam("b_", m, |b| {
                            let mi = b.lam("_", m, |_| m);
                            let a_inf = |b: &Builder<'_>, na: TermHandle| {
                                let r_fin = b.lam("qb", bi, |b| {
                                    let na1 = b.shift(na, 0, 1);
                                    b.apps(
                                        brec,
                                        &[
                                            b.lam("_", bi, |_| m),
                                            signed_inf(b, na1),
                                            b.lam("_", p, |b| signed_inf(b, b.shift(na1, 0, 1))),
                                            b.lam("_", p, |b| {
                                                signed_inf(b, two_not(b, b.shift(na1, 0, 1)))
                                            }),
                                            b.var("qb"),
                                        ],
                                    )
                                });
                                b.apps(
                                    irec,
                                    &[
                                        mi,
                                        b.c0(ieee.ieee_nan),
                                        b.c0(ieee.ieee_nan),
                                        b.c0(ieee.ieee_nan),
                                        signed_inf(b, two_not(b, na)),
                                        r_fin,
                                        b.var("b_"),
                                    ],
                                )
                            };
                            let a_zero = |b: &Builder<'_>, na: TermHandle| {
                                let r_fin = b.lam("qb", bi, |b| {
                                    let na1 = b.shift(na, 0, 1);
                                    b.apps(
                                        brec,
                                        &[
                                            b.lam("_", bi, |_| m),
                                            b.c0(ieee.ieee_nan),
                                            b.lam("_", p, |b| signed_zero(b, b.shift(na1, 0, 1))),
                                            b.lam("_", p, |b| {
                                                signed_zero(b, two_not(b, b.shift(na1, 0, 1)))
                                            }),
                                            b.var("qb"),
                                        ],
                                    )
                                });
                                b.apps(
                                    irec,
                                    &[
                                        mi,
                                        b.c0(ieee.ieee_nan),
                                        signed_zero(b, two_not(b, na)),
                                        signed_zero(b, na),
                                        b.c0(ieee.ieee_nan),
                                        r_fin,
                                        b.var("b_"),
                                    ],
                                )
                            };
                            let a_nz = |b: &Builder<'_>, na: TermHandle| {
                                b.lam("mag1", p, |b| {
                                    let na1 = b.shift(na, 0, 1);
                                    let r_fin = b.lam("qb", bi, |b| {
                                        let na2 = b.shift(na1, 0, 1);
                                        b.apps(
                                            brec,
                                            &[
                                                b.lam("_", bi, |_| m),
                                                signed_inf(b, na2),
                                                b.lam("mag2", p, |b| {
                                                    div_mag(
                                                        b,
                                                        b.shift(na2, 0, 1),
                                                        b.var("mag1"),
                                                        b.var("mag2"),
                                                    )
                                                }),
                                                b.lam("mag2", p, |b| {
                                                    div_mag(
                                                        b,
                                                        two_not(b, b.shift(na2, 0, 1)),
                                                        b.var("mag1"),
                                                        b.var("mag2"),
                                                    )
                                                }),
                                                b.var("qb"),
                                            ],
                                        )
                                    });
                                    b.apps(
                                        irec,
                                        &[
                                            mi,
                                            b.c0(ieee.ieee_nan),
                                            signed_zero(b, two_not(b, na1)),
                                            signed_zero(b, na1),
                                            signed_inf(b, two_not(b, na1)),
                                            r_fin,
                                            b.var("b_"),
                                        ],
                                    )
                                })
                            };
                            let a_fin = b.lam("qa", bi, |b| {
                                b.apps(
                                    brec,
                                    &[
                                        b.lam("_", bi, |_| m),
                                        a_zero(b, b.two_zero()),
                                        a_nz(b, b.two_zero()),
                                        a_nz(b, b.two_one()),
                                        b.var("qa"),
                                    ],
                                )
                            });
                            b.apps(
                                irec,
                                &[
                                    mi,
                                    b.c0(ieee.ieee_nan),
                                    a_inf(b, b.two_one()),
                                    a_inf(b, b.two_zero()),
                                    a_zero(b, b.two_one()),
                                    a_fin,
                                    b.var("a"),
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
        |b| b.arrow(b.c0(bin.bin_int), b.c0(bin.bin_int)),
        |b| {
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", bi, |b| {
                b.apps(
                    brec,
                    &[
                        b.lam("_", bi, |_| bi),
                        b.c0(bin.bin_zero),
                        b.lam("a", p, |b| b.app1(bin.bin_pos_ctor, b.var("a"))),
                        b.lam("a", p, |b| b.app1(bin.bin_pos_ctor, b.var("a"))),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let bin_is_neg = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_int), b.two()),
        |b| {
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", bi, |b| {
                b.apps(
                    brec,
                    &[
                        b.lam("_", bi, |_| two),
                        b.two_zero(),
                        b.lam("_", p, |b| b.two_zero()),
                        b.lam("_", p, |b| b.two_one()),
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    // Helper: BPos a = BPos b -> a = b; BZero = BPos a -> goal
    let bin_pos_inj = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            b.pi("a", p, |b| {
                b.pi("b_", p, |b| {
                    b.arrow(
                        b.id(
                            bi,
                            b.app1(bin.bin_pos_ctor, b.var("a")),
                            b.app1(bin.bin_pos_ctor, b.var("b_")),
                        ),
                        b.id(p, b.var("a"), b.var("b_")),
                    )
                })
            })
        },
        |b| {
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let proj = b.lam("z", bi, |b| {
                b.apps(
                    brec,
                    &[
                        b.lam("_", bi, |_| p),
                        b.c0(bin.pos_one),
                        b.lam("x", p, |b| b.var("x")),
                        b.lam("x", p, |b| b.var("x")),
                        b.var("z"),
                    ],
                )
            });
            b.lam("a", p, |b| {
                b.lam("b_", p, |b| {
                    b.lam(
                        "h",
                        b.id(
                            bi,
                            b.app1(bin.bin_pos_ctor, b.var("a")),
                            b.app1(bin.bin_pos_ctor, b.var("b_")),
                        ),
                        |b| {
                            b.cong(
                                bi,
                                p,
                                proj,
                                b.app1(bin.bin_pos_ctor, b.var("a")),
                                b.app1(bin.bin_pos_ctor, b.var("b_")),
                                b.var("h"),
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
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let m = b.c0(ieee.ieee_meaning);
            let params = [
                ("fmt", ft),
                ("dir", dt),
                ("q1", bi),
                ("q2", bi),
                ("mag1", p),
                ("mag2", p),
                ("num", p),
                ("sig2", p),
                ("q", p),
                ("r", bi),
                ("exp_q", bi),
                ("neg", two),
            ];
            bind_pis(b, &params, |b| {
                let fmt = b.var("fmt");
                let dir = b.var("dir");
                let q1 = b.var("q1");
                let q2 = b.var("q2");
                let mag1 = b.var("mag1");
                let mag2 = b.var("mag2");
                let num = b.var("num");
                let sig2 = b.var("sig2");
                let q = b.var("q");
                let r = b.var("r");
                let exp_q = b.var("exp_q");
                let neg = b.var("neg");
                let goal = b.id(
                    m,
                    b.apps(
                        b.c0(ieee_div),
                        &[
                            fmt,
                            dir,
                            b.app1(ieee.ieee_finite, q1),
                            b.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    b.apps(
                        b.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            neg,
                            exp_q,
                            b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, q), r),
                        ],
                    ),
                );
                let h1 = b.id(bi, b.app1(bin_abs, q1), b.app1(bin.bin_pos_ctor, mag1));
                let h2 = b.id(bi, b.app1(bin_abs, q2), b.app1(bin.bin_pos_ctor, mag2));
                let h3 = b.id(
                    two,
                    two_xor(b, b.app1(bin_is_neg, q1), b.app1(bin_is_neg, q2)),
                    neg,
                );
                let h4 = b.id(p, b.apps(b.c0(div_num), &[fmt, mag1, mag2]), num);
                let h5 = b.id(p, b.app2(div_den, fmt, mag2), sig2);
                let h6 = b.id(bi, b.apps(b.c0(div_exp), &[fmt, mag1, mag2]), exp_q);
                let h7 = b.id(
                    bi,
                    b.app2(
                        arith.bin_add,
                        b.app1(bin.bin_pos_ctor, b.app2(arith.pos_mul, q, sig2)),
                        r,
                    ),
                    b.app1(bin.bin_pos_ctor, num),
                );
                let h8 = b.id(two, b.app2(bin.bin_le, b.c0(bin.bin_zero), r), b.two_one());
                let h9 = b.id(
                    two,
                    b.app2(bin.bin_lt, r, b.app1(bin.bin_pos_ctor, sig2)),
                    b.two_one(),
                );
                fold_arrows(b, &[h1, h2, h3, h4, h5, h6, h7, h8, h9], goal)
            })
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let bdr = b.c0(bds.bin_div_rem_ty);
            let m = b.c0(ieee.ieee_meaning);
            let brec = b.c_level(bin.bin_int_rec, 0);

            // Discriminate BZero = BPos x -> goal
            let disc_z_pos = |b: &Builder<'_>, x: TermHandle, eq: TermHandle, goal: TermHandle| {
                let mot = b.lam("_z", bi, |b| {
                    b.lam("_p", b.id(bi, b.c0(bin.bin_zero), b.var("_z")), |b| {
                        let goal2 = b.shift(goal, 0, 2);
                        b.apps(
                            b.c_level(bin.bin_int_rec, 1),
                            &[
                                b.lam("_", bi, |b| b.type_n(0)),
                                b.id(two, b.two_zero(), b.two_zero()),
                                b.lam("_", p, |b| b.shift(goal2, 0, 1)),
                                b.lam("_", p, |b| b.shift(goal2, 0, 1)),
                                b.var("_z"),
                            ],
                        )
                    })
                });
                b.id_elim(
                    mot,
                    b.refl(two, b.two_zero()),
                    b.app1(bin.bin_pos_ctor, x),
                    eq,
                )
            };

            // Core proof once `a1 = mag1`, `a2 = mag2`, and `neg_val = neg`!
            let prove_core = |b: &Builder<'_>,
                              a1: TermHandle,
                              a2: TermHandle,
                              neg_val: TermHandle,
                              h1: TermHandle,
                              h2: TermHandle,
                              h3: TermHandle| {
                let fmt = b.var("fmt");
                let dir = b.var("dir");
                let mag1 = b.var("mag1");
                let mag2 = b.var("mag2");
                let num = b.var("num");
                let sig2 = b.var("sig2");
                let q = b.var("q");
                let r = b.var("r");
                let exp_q = b.var("exp_q");
                let neg = b.var("neg");
                let eq_a1 = b.apps(b.c0(bin_pos_inj), &[a1, mag1, h1]);
                let eq_a2 = b.apps(b.c0(bin_pos_inj), &[a2, mag2, h2]);
                let raw_t = |b: &Builder<'_>, ng: TermHandle, m1: TermHandle, m2: TermHandle| {
                    b.apps(
                        b.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            ng,
                            b.apps(b.c0(div_exp), &[fmt, m1, m2]),
                            b.app2(
                                bds.pos_div_rem,
                                b.apps(b.c0(div_num), &[fmt, m1, m2]),
                                b.app2(div_den, fmt, m2),
                            ),
                        ],
                    )
                };
                // 1. Rewrite a1 -> mag1, a2 -> mag2, neg_val -> neg
                let s1 = b.cong(
                    p,
                    m,
                    b.lam("_w", p, |b| {
                        let fmt = b.var("fmt");
                        let dir = b.var("dir");
                        let a2_1 = b.shift(a2, 0, 1);
                        let nv_1 = b.shift(neg_val, 0, 1);
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                nv_1,
                                b.apps(b.c0(div_exp), &[fmt, b.var("_w"), a2_1]),
                                b.app2(
                                    bds.pos_div_rem,
                                    b.apps(b.c0(div_num), &[fmt, b.var("_w"), a2_1]),
                                    b.app2(div_den, fmt, a2_1),
                                ),
                            ],
                        )
                    }),
                    a1,
                    mag1,
                    eq_a1,
                );
                let s2 = b.cong(
                    p,
                    m,
                    b.lam("_w", p, |b| {
                        let fmt = b.var("fmt");
                        let dir = b.var("dir");
                        let m1 = b.var("mag1");
                        let nv_1 = b.shift(neg_val, 0, 1);
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                nv_1,
                                b.apps(b.c0(div_exp), &[fmt, m1, b.var("_w")]),
                                b.app2(
                                    bds.pos_div_rem,
                                    b.apps(b.c0(div_num), &[fmt, m1, b.var("_w")]),
                                    b.app2(div_den, fmt, b.var("_w")),
                                ),
                            ],
                        )
                    }),
                    a2,
                    mag2,
                    eq_a2,
                );
                let s3 = b.cong(
                    two,
                    m,
                    b.lam("_w", two, |b| {
                        let fmt = b.var("fmt");
                        let dir = b.var("dir");
                        let m1 = b.var("mag1");
                        let m2 = b.var("mag2");
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                fmt,
                                dir,
                                b.var("_w"),
                                b.apps(b.c0(div_exp), &[fmt, m1, m2]),
                                b.app2(
                                    bds.pos_div_rem,
                                    b.apps(b.c0(div_num), &[fmt, m1, m2]),
                                    b.app2(div_den, fmt, m2),
                                ),
                            ],
                        )
                    }),
                    neg_val,
                    neg,
                    h3,
                );
                // 2. Rewrite div_exp -> exp_q, div_num -> num, div_den -> sig2
                let dn = b.apps(b.c0(div_num), &[fmt, mag1, mag2]);
                let dd = b.app2(div_den, fmt, mag2);
                let de = b.apps(b.c0(div_exp), &[fmt, mag1, mag2]);
                let s4 = b.cong(
                    bi,
                    m,
                    b.lam("_w", bi, |b| {
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("neg"),
                                b.var("_w"),
                                b.app2(bds.pos_div_rem, b.shift(dn, 0, 1), b.shift(dd, 0, 1)),
                            ],
                        )
                    }),
                    de,
                    exp_q,
                    b.var("h6"),
                );
                let s5 = b.cong(
                    p,
                    m,
                    b.lam("_w", p, |b| {
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("neg"),
                                b.var("exp_q"),
                                b.app2(bds.pos_div_rem, b.var("_w"), b.shift(dd, 0, 1)),
                            ],
                        )
                    }),
                    dn,
                    num,
                    b.var("h4"),
                );
                let s6 = b.cong(
                    p,
                    m,
                    b.lam("_w", p, |b| {
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("neg"),
                                b.var("exp_q"),
                                b.app2(bds.pos_div_rem, b.var("num"), b.var("_w")),
                            ],
                        )
                    }),
                    dd,
                    sig2,
                    b.var("h5"),
                );
                // 3. Rewrite pos_div_rem num sig2 -> MkBDR (BPos q) r via pos_div_rem_unique!
                let uniq = b.apps(
                    b.c0(bds.pos_div_rem_unique),
                    &[num, sig2, q, r, b.var("h7"), b.var("h8"), b.var("h9")],
                );
                let s7 = b.cong(
                    bdr,
                    m,
                    b.lam("_w", bdr, |b| {
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[
                                b.var("fmt"),
                                b.var("dir"),
                                b.var("neg"),
                                b.var("exp_q"),
                                b.var("_w"),
                            ],
                        )
                    }),
                    b.app2(bds.pos_div_rem, num, sig2),
                    b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, q), r),
                    uniq,
                );
                b.trans_chain(
                    m,
                    raw_t(b, neg_val, a1, a2),
                    &[
                        (raw_t(b, neg_val, mag1, a2), s1),
                        (raw_t(b, neg_val, mag1, mag2), s2),
                        (raw_t(b, neg, mag1, mag2), s3),
                        (
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[fmt, dir, neg, exp_q, b.app2(bds.pos_div_rem, dn, dd)],
                            ),
                            s4,
                        ),
                        (
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[fmt, dir, neg, exp_q, b.app2(bds.pos_div_rem, num, dd)],
                            ),
                            s5,
                        ),
                        (
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[fmt, dir, neg, exp_q, b.app2(bds.pos_div_rem, num, sig2)],
                            ),
                            s6,
                        ),
                        (
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[
                                    fmt,
                                    dir,
                                    neg,
                                    exp_q,
                                    b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, q), r),
                                ],
                            ),
                            s7,
                        ),
                    ],
                )
            };

            let body_for = |b: &Builder<'_>, q1: TermHandle, q2: TermHandle| {
                let fmt = b.var("fmt");
                let dir = b.var("dir");
                let mag1 = b.var("mag1");
                let mag2 = b.var("mag2");
                let num = b.var("num");
                let sig2 = b.var("sig2");
                let q = b.var("q");
                let r = b.var("r");
                let exp_q = b.var("exp_q");
                let neg = b.var("neg");
                let goal = b.id(
                    m,
                    b.apps(
                        b.c0(ieee_div),
                        &[
                            fmt,
                            dir,
                            b.app1(ieee.ieee_finite, q1),
                            b.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    b.apps(
                        b.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            neg,
                            exp_q,
                            b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, q), r),
                        ],
                    ),
                );
                let h1 = b.id(bi, b.app1(bin_abs, q1), b.app1(bin.bin_pos_ctor, mag1));
                let h2 = b.id(bi, b.app1(bin_abs, q2), b.app1(bin.bin_pos_ctor, mag2));
                let h3 = b.id(
                    two,
                    two_xor(b, b.app1(bin_is_neg, q1), b.app1(bin_is_neg, q2)),
                    neg,
                );
                let h4 = b.id(p, b.apps(b.c0(div_num), &[fmt, mag1, mag2]), num);
                let h5 = b.id(p, b.app2(div_den, fmt, mag2), sig2);
                let h6 = b.id(bi, b.apps(b.c0(div_exp), &[fmt, mag1, mag2]), exp_q);
                let h7 = b.id(
                    bi,
                    b.app2(
                        arith.bin_add,
                        b.app1(bin.bin_pos_ctor, b.app2(arith.pos_mul, q, sig2)),
                        r,
                    ),
                    b.app1(bin.bin_pos_ctor, num),
                );
                let h8 = b.id(two, b.app2(bin.bin_le, b.c0(bin.bin_zero), r), b.two_one());
                let h9 = b.id(
                    two,
                    b.app2(bin.bin_lt, r, b.app1(bin.bin_pos_ctor, sig2)),
                    b.two_one(),
                );
                fold_arrows(b, &[h1, h2, h3, h4, h5, h6, h7, h8, h9], goal)
            };

            let wrap_hyps =
                |b: &Builder<'_>,
                 q1: TermHandle,
                 q2: TermHandle,
                 inner: &dyn Fn(&Builder<'_>) -> TermHandle| {
                    let fmt = b.var("fmt");
                    let mag1 = b.var("mag1");
                    let mag2 = b.var("mag2");
                    let num = b.var("num");
                    let sig2 = b.var("sig2");
                    let q = b.var("q");
                    let r = b.var("r");
                    let exp_q = b.var("exp_q");
                    let neg = b.var("neg");
                    let hyps = [
                        (
                            "h1",
                            b.id(bi, b.app1(bin_abs, q1), b.app1(bin.bin_pos_ctor, mag1)),
                        ),
                        (
                            "h2",
                            b.id(bi, b.app1(bin_abs, q2), b.app1(bin.bin_pos_ctor, mag2)),
                        ),
                        (
                            "h3",
                            b.id(
                                two,
                                two_xor(b, b.app1(bin_is_neg, q1), b.app1(bin_is_neg, q2)),
                                neg,
                            ),
                        ),
                        (
                            "h4",
                            b.id(p, b.apps(b.c0(div_num), &[fmt, mag1, mag2]), num),
                        ),
                        ("h5", b.id(p, b.app2(div_den, fmt, mag2), sig2)),
                        (
                            "h6",
                            b.id(bi, b.apps(b.c0(div_exp), &[fmt, mag1, mag2]), exp_q),
                        ),
                        (
                            "h7",
                            b.id(
                                bi,
                                b.app2(
                                    arith.bin_add,
                                    b.app1(bin.bin_pos_ctor, b.app2(arith.pos_mul, q, sig2)),
                                    r,
                                ),
                                b.app1(bin.bin_pos_ctor, num),
                            ),
                        ),
                        (
                            "h8",
                            b.id(two, b.app2(bin.bin_le, b.c0(bin.bin_zero), r), b.two_one()),
                        ),
                        (
                            "h9",
                            b.id(
                                two,
                                b.app2(bin.bin_lt, r, b.app1(bin.bin_pos_ctor, sig2)),
                                b.two_one(),
                            ),
                        ),
                    ];
                    bind_lams_shifted(b, &hyps, 0, |b| inner(b))
                };

            let goal_for = |b: &Builder<'_>, q1: TermHandle, q2: TermHandle| {
                b.id(
                    m,
                    b.apps(
                        b.c0(ieee_div),
                        &[
                            b.var("fmt"),
                            b.var("dir"),
                            b.app1(ieee.ieee_finite, q1),
                            b.app1(ieee.ieee_finite, q2),
                        ],
                    ),
                    b.apps(
                        b.c0(ieee_div_from_qr),
                        &[
                            b.var("fmt"),
                            b.var("dir"),
                            b.var("neg"),
                            b.var("exp_q"),
                            b.app2(
                                bds.bin_div_rem_mk,
                                b.app1(bin.bin_pos_ctor, b.var("q")),
                                b.var("r"),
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
                ("mag1", p),
                ("mag2", p),
                ("num", p),
                ("sig2", p),
                ("q", p),
                ("r", bi),
                ("exp_q", bi),
                ("neg", two),
            ];
            bind_lams(b, &params, |b| {
                let m1 = b.lam("q1_", bi, |b| body_for(b, b.var("q1_"), b.var("q2")));
                let q1_z = wrap_hyps(b, b.c0(bin.bin_zero), b.var("q2"), &|b| {
                    let goal = goal_for(b, b.c0(bin.bin_zero), b.var("q2"));
                    disc_z_pos(b, b.var("mag1"), b.var("h1"), goal)
                });
                let q1_nz = |b: &Builder<'_>, q1_neg: bool| {
                    let ctor1 = if q1_neg {
                        bin.bin_neg_ctor
                    } else {
                        bin.bin_pos_ctor
                    };
                    b.lam("a1", p, |b| {
                        let m2 = b.lam("q2_", bi, |b| {
                            body_for(b, b.app1(ctor1, b.var("a1")), b.var("q2_"))
                        });
                        let q2_z =
                            wrap_hyps(b, b.app1(ctor1, b.var("a1")), b.c0(bin.bin_zero), &|b| {
                                let goal =
                                    goal_for(b, b.app1(ctor1, b.var("a1")), b.c0(bin.bin_zero));
                                disc_z_pos(b, b.var("mag2"), b.var("h2"), goal)
                            });
                        let q2_nz = |b: &Builder<'_>, q2_neg: bool| {
                            let ctor2 = if q2_neg {
                                bin.bin_neg_ctor
                            } else {
                                bin.bin_pos_ctor
                            };
                            b.lam("a2", p, |b| {
                                let neg_lit = if q1_neg != q2_neg {
                                    b.two_one()
                                } else {
                                    b.two_zero()
                                };
                                wrap_hyps(
                                    b,
                                    b.app1(ctor1, b.var("a1")),
                                    b.app1(ctor2, b.var("a2")),
                                    &|b| {
                                        prove_core(
                                            b,
                                            b.var("a1"),
                                            b.var("a2"),
                                            neg_lit,
                                            b.var("h1"),
                                            b.var("h2"),
                                            b.var("h3"),
                                        )
                                    },
                                )
                            })
                        };
                        b.apps(
                            brec,
                            &[m2, q2_z, q2_nz(b, false), q2_nz(b, true), b.var("q2")],
                        )
                    })
                };
                b.apps(
                    brec,
                    &[m1, q1_z, q1_nz(b, false), q1_nz(b, true), b.var("q1")],
                )
            })
        },
    )?;

    // 6. ieee_sqrt : IeeeFormat -> IeeeRoundDir -> IeeeMeaning -> IeeeMeaning
    let ieee_sqrt = push_def(
        arena,
        declarations,
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(ft, b.arrow(dt, b.arrow(m, m)))
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("fmt", ft, |b| {
                b.lam("dir", dt, |b| {
                    b.lam("a", m, |b| {
                        let mi = b.lam("_", m, |_| m);
                        let c_fin = b.lam("qa", bi, |b| {
                            b.apps(
                                brec,
                                &[
                                    b.lam("_", bi, |_| m),
                                    b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                                    b.lam("mag", p, |b| {
                                        b.apps(
                                            b.c0(ieee_div_from_qr),
                                            &[
                                                b.var("fmt"),
                                                b.var("dir"),
                                                b.two_zero(),
                                                b.app2(sqrt_exp, b.var("fmt"), b.var("mag")),
                                                b.app1(
                                                    bds.pos_isqrt_rem,
                                                    b.app2(sqrt_rad, b.var("fmt"), b.var("mag")),
                                                ),
                                            ],
                                        )
                                    }),
                                    b.lam("_", p, |b| b.c0(ieee.ieee_nan)),
                                    b.var("qa"),
                                ],
                            )
                        });
                        b.apps(
                            irec,
                            &[
                                mi,
                                b.c0(ieee.ieee_nan),
                                b.c0(ieee.ieee_nan),
                                b.c0(ieee.ieee_pos_inf),
                                b.c0(ieee.ieee_neg_zero),
                                c_fin,
                                b.var("a"),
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
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let m = b.c0(ieee.ieee_meaning);
            let params = [
                ("fmt", ft),
                ("dir", dt),
                ("mag", p),
                ("rad", p),
                ("s", p),
                ("r", bi),
                ("half_exp", bi),
            ];
            bind_pis(b, &params, |b| {
                let fmt = b.var("fmt");
                let dir = b.var("dir");
                let mag = b.var("mag");
                let rad = b.var("rad");
                let s = b.var("s");
                let r = b.var("r");
                let half_exp = b.var("half_exp");
                let goal = b.id(
                    m,
                    b.apps(
                        b.c0(ieee_sqrt),
                        &[
                            fmt,
                            dir,
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, mag)),
                        ],
                    ),
                    b.apps(
                        b.c0(ieee_div_from_qr),
                        &[
                            fmt,
                            dir,
                            b.two_zero(),
                            half_exp,
                            b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, s), r),
                        ],
                    ),
                );
                let h1 = b.id(p, b.app2(sqrt_rad, fmt, mag), rad);
                let h2 = b.id(bi, b.app2(sqrt_exp, fmt, mag), half_exp);
                let h3 = b.id(
                    bi,
                    b.app2(
                        arith.bin_add,
                        b.app1(bin.bin_pos_ctor, b.app2(arith.pos_mul, s, s)),
                        r,
                    ),
                    b.app1(bin.bin_pos_ctor, rad),
                );
                let h4 = b.id(two, b.app2(bin.bin_le, b.c0(bin.bin_zero), r), b.two_one());
                let h5 = b.id(
                    two,
                    b.app2(
                        bin.bin_le,
                        r,
                        b.app1(bin.bin_pos_ctor, b.app1(bin.pos_x0, s)),
                    ),
                    b.two_one(),
                );
                fold_arrows(b, &[h1, h2, h3, h4, h5], goal)
            })
        },
        |b| {
            let ft = b.c0(ia.fmt_ty);
            let dt = b.c0(ia.dir_ty);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let bdr = b.c0(bds.bin_div_rem_ty);
            let m = b.c0(ieee.ieee_meaning);
            let params = [
                ("fmt", ft),
                ("dir", dt),
                ("mag", p),
                ("rad", p),
                ("s", p),
                ("r", bi),
                ("half_exp", bi),
            ];
            bind_lams(b, &params, |b| {
                let fmt = b.var("fmt");
                let mag = b.var("mag");
                let rad = b.var("rad");
                let s = b.var("s");
                let r = b.var("r");
                let half_exp = b.var("half_exp");
                let hyps = [
                    ("h1", b.id(p, b.app2(sqrt_rad, fmt, mag), rad)),
                    ("h2", b.id(bi, b.app2(sqrt_exp, fmt, mag), half_exp)),
                    (
                        "h3",
                        b.id(
                            bi,
                            b.app2(
                                arith.bin_add,
                                b.app1(bin.bin_pos_ctor, b.app2(arith.pos_mul, s, s)),
                                r,
                            ),
                            b.app1(bin.bin_pos_ctor, rad),
                        ),
                    ),
                    (
                        "h4",
                        b.id(two, b.app2(bin.bin_le, b.c0(bin.bin_zero), r), b.two_one()),
                    ),
                    (
                        "h5",
                        b.id(
                            two,
                            b.app2(
                                bin.bin_le,
                                r,
                                b.app1(bin.bin_pos_ctor, b.app1(bin.pos_x0, s)),
                            ),
                            b.two_one(),
                        ),
                    ),
                ];
                bind_lams_shifted(b, &hyps, 0, |b| {
                    let fmt = b.var("fmt");
                    let dir = b.var("dir");
                    let mag = b.var("mag");
                    let rad = b.var("rad");
                    let s = b.var("s");
                    let r = b.var("r");
                    let half_exp = b.var("half_exp");
                    let sr = b.app2(sqrt_rad, fmt, mag);
                    let se = b.app2(sqrt_exp, fmt, mag);
                    let p1 = b.cong(
                        bi,
                        m,
                        b.lam("_w", bi, |b| {
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.two_zero(),
                                    b.var("_w"),
                                    b.app1(bds.pos_isqrt_rem, b.shift(sr, 0, 1)),
                                ],
                            )
                        }),
                        se,
                        half_exp,
                        b.var("h2"),
                    );
                    let p2 = b.cong(
                        p,
                        m,
                        b.lam("_w", p, |b| {
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.two_zero(),
                                    b.var("half_exp"),
                                    b.app1(bds.pos_isqrt_rem, b.var("_w")),
                                ],
                            )
                        }),
                        sr,
                        rad,
                        b.var("h1"),
                    );
                    let uniq = b.apps(
                        b.c0(bds.pos_isqrt_rem_unique),
                        &[rad, s, r, b.var("h3"), b.var("h4"), b.var("h5")],
                    );
                    let p3 = b.cong(
                        bdr,
                        m,
                        b.lam("_w", bdr, |b| {
                            b.apps(
                                b.c0(ieee_div_from_qr),
                                &[
                                    b.var("fmt"),
                                    b.var("dir"),
                                    b.two_zero(),
                                    b.var("half_exp"),
                                    b.var("_w"),
                                ],
                            )
                        }),
                        b.app1(bds.pos_isqrt_rem, rad),
                        b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, s), r),
                        uniq,
                    );
                    b.trans_chain(
                        m,
                        b.apps(
                            b.c0(ieee_div_from_qr),
                            &[fmt, dir, b.two_zero(), se, b.app1(bds.pos_isqrt_rem, sr)],
                        ),
                        &[
                            (
                                b.apps(
                                    b.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        b.two_zero(),
                                        half_exp,
                                        b.app1(bds.pos_isqrt_rem, sr),
                                    ],
                                ),
                                p1,
                            ),
                            (
                                b.apps(
                                    b.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        b.two_zero(),
                                        half_exp,
                                        b.app1(bds.pos_isqrt_rem, rad),
                                    ],
                                ),
                                p2,
                            ),
                            (
                                b.apps(
                                    b.c0(ieee_div_from_qr),
                                    &[
                                        fmt,
                                        dir,
                                        b.two_zero(),
                                        half_exp,
                                        b.app2(bds.bin_div_rem_mk, b.app1(bin.bin_pos_ctor, s), r),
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

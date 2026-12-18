// Emits checked bit-list primitives, IEEE-754 negate/min/max, and binary32/binary64 widen/narrow operations.

use super::*;

/// Emit checked IEEE-754 bit-manipulation helpers, negate/min/max, and
/// binary32/binary64 widening and narrowing operations (`ieee_widen_32_to_64`,
/// `ieee_narrow_64_to_32`).
pub(in crate::arithmetic) fn emit_ieee_basic_ops(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    ieee: IeeeOps,
) -> Option<IeeeBasicOps> {
    let pos_t = arena.insert(Term::Constant {
        declaration: bin.bin_pos,
        levels: Vec::new(),
    });

    // 1. Inductive BitList := BNil | B0 BitList | B1 BitList
    let bit_list = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![
            vec![],
            vec![PlainField::Recursive],
            vec![PlainField::Recursive],
        ])?,
    )?;
    let (bit_nil, bit_0, bit_1, bit_list_rec) =
        (bit_list + 1, bit_list + 2, bit_list + 3, bit_list + 4);
    let bit_list_t = arena.insert(Term::Constant {
        declaration: bit_list,
        levels: Vec::new(),
    });

    // 2. Inductive Count := CZ | CS Count
    let count = push_inductive(arena, declarations, PlainData::recursive(vec![0, 1])?)?;
    let (count_z, count_s, count_rec) = (count + 1, count + 2, count + 3);
    let count_t = arena.insert(Term::Constant {
        declaration: count,
        levels: Vec::new(),
    });

    // 3. Inductive SplitBits := SSmall BinPos | SFull BinPos BitList
    let split_bits_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![
            vec![PlainField::Payload(pos_t)],
            vec![PlainField::Payload(pos_t), PlainField::Payload(bit_list_t)],
        ])?,
    )?;
    let (split_small, split_full, split_bits_rec) =
        (split_bits_ty + 1, split_bits_ty + 2, split_bits_ty + 3);

    // 4. Inductive StripMsb := MkStrip BitList Count
    let strip_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bit_list_t),
            PlainField::Payload(count_t),
        ]])?,
    )?;
    let (strip_mk, strip_rec) = (strip_ty + 1, strip_ty + 2);

    // 5. Inductive SplitList := MkSL BitList BitList  (low_n, high_rest)
    let sl_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(bit_list_t),
            PlainField::Payload(bit_list_t),
        ]])?,
    )?;
    let (sl_mk, sl_rec) = (sl_ty + 1, sl_ty + 2);

    // 6. Inductive NarrowRes := NZero | NInf | NFin BinPos
    let narrow_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![], vec![], vec![PlainField::Payload(pos_t)]])?,
    )?;
    let (narrow_zero, narrow_inf, narrow_fin, narrow_rec) =
        (narrow_ty + 1, narrow_ty + 2, narrow_ty + 3, narrow_ty + 4);

    // 7. prepend_bits : BitList -> BinPos -> BinPos
    let prepend_bits = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(bit_list),
                b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
            )
        },
        |b| {
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| b.arrow(p, p));
                let c_nil = b.lam("hi", p, |b| b.var("hi"));
                let c_0 = b.lam("_t", bl, |b| {
                    b.lam("ih", b.arrow(p, p), |b| {
                        b.lam("hi", p, |b| {
                            b.app1(bin.pos_x0, b.apps(b.var("ih"), &[b.var("hi")]))
                        })
                    })
                });
                let c_1 = b.lam("_t", bl, |b| {
                    b.lam("ih", b.arrow(p, p), |b| {
                        b.lam("hi", p, |b| {
                            b.app1(bin.pos_x1, b.apps(b.var("ih"), &[b.var("hi")]))
                        })
                    })
                });
                b.apps(rec, &[m, c_nil, c_0, c_1, b.var("l")])
            })
        },
    )?;

    // 8. prepend_zeros : Count -> BinPos -> BinPos
    let prepend_zeros = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos))),
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let rec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("_", ct, |_| b.arrow(p, p));
                let cz = b.lam("x", p, |b| b.var("x"));
                let cs = b.lam("_k", ct, |b| {
                    b.lam("ih", b.arrow(p, p), |b| {
                        b.lam("x", p, |b| {
                            b.app1(bin.pos_x0, b.apps(b.var("ih"), &[b.var("x")]))
                        })
                    })
                });
                b.apps(rec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // 9. split_bits : Count -> BinPos -> SplitBits
    let split_bits = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bin.bin_pos), b.c0(split_bits_ty))),
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let bl = b.c0(bit_list);
            let crec = b.c_level(count_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let srec = b.c_level(split_bits_rec, 0);
            let mc = b.lam("_", ct, |_| b.arrow(p, sb));
            let cz = b.lam("x", p, |b| b.app2(split_full, b.var("x"), b.c0(bit_nil)));
            let cs = b.lam("_k", ct, |b| {
                b.lam("ih", b.arrow(p, sb), |b| {
                    b.lam("x", p, |b| {
                        let mp = b.lam("_", p, |_| sb);
                        let p1 = b.app1(split_small, b.c0(bin.pos_one));
                        let step = |b: &Builder<'_>, bit1: bool| {
                            let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                            let bctor = if bit1 { bit_1 } else { bit_0 };
                            b.lam("r", p, |b| {
                                b.lam("_ihp", sb, |b| {
                                    let ms = b.lam("_", sb, |_| sb);
                                    let br_s = b.lam("q", p, |b| {
                                        b.app1(split_small, b.app1(pctor, b.var("q")))
                                    });
                                    let br_f = b.lam("hi", p, |b| {
                                        b.lam("lo", bl, |b| {
                                            b.app2(
                                                split_full,
                                                b.var("hi"),
                                                b.app1(bctor, b.var("lo")),
                                            )
                                        })
                                    });
                                    b.apps(
                                        srec,
                                        &[ms, br_s, br_f, b.apps(b.var("ih"), &[b.var("r")])],
                                    )
                                })
                            })
                        };
                        b.apps(prec, &[mp, p1, step(b, false), step(b, true), b.var("x")])
                    })
                })
            });
            b.lam("n", ct, |b| b.apps(crec, &[mc, cz, cs, b.var("n")]))
        },
    )?;

    // 10. bitlist_all_zero, bitlist_all_one, bitlist_to_pos_opt (only nonzero)
    let bitlist_all_zero = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.two()),
        |b| {
            let bl = b.c0(bit_list);
            let two = b.two();
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| two);
                b.apps(
                    rec,
                    &[
                        m,
                        b.two_one(),
                        b.lam("_t", bl, |b| b.lam("ih", two, |b| b.var("ih"))),
                        b.lam("_t", bl, |b| b.lam("_ih", two, |b| b.two_zero())),
                        b.var("l"),
                    ],
                )
            })
        },
    )?;

    let bitlist_all_one = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.two()),
        |b| {
            let bl = b.c0(bit_list);
            let two = b.two();
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| two);
                b.apps(
                    rec,
                    &[
                        m,
                        b.two_one(),
                        b.lam("_t", bl, |b| b.lam("_ih", two, |b| b.two_zero())),
                        b.lam("_t", bl, |b| b.lam("ih", two, |b| b.var("ih"))),
                        b.var("l"),
                    ],
                )
            })
        },
    )?;

    // bitlist_to_bin : BitList -> BinInt
    let bitlist_to_bin = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.c0(bin.bin_int)),
        |b| {
            let bl = b.c0(bit_list);
            let bi = b.c0(bin.bin_int);
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| bi);
                b.apps(
                    rec,
                    &[
                        m,
                        b.c0(bin.bin_zero),
                        b.lam("_t", bl, |b| {
                            b.lam("ih", bi, |b| b.app1(arith.bin_double, b.var("ih")))
                        }),
                        b.lam("_t", bl, |b| {
                            b.lam("ih", bi, |b| b.app1(arith.bin_odd, b.var("ih")))
                        }),
                        b.var("l"),
                    ],
                )
            })
        },
    )?;

    // split_bitlist : Count -> BitList -> SplitList (low_n, hi_rest)
    let split_bitlist = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bit_list), b.c0(sl_ty))),
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let sl = b.c0(sl_ty);
            let crec = b.c_level(count_rec, 0);
            let brec = b.c_level(bit_list_rec, 0);
            let srec = b.c_level(sl_rec, 0);
            let mc = b.lam("_", ct, |_| b.arrow(bl, sl));
            let cz = b.lam("l", bl, |b| b.app2(sl_mk, b.c0(bit_nil), b.var("l")));
            let cs = b.lam("_k", ct, |b| {
                b.lam("ih", b.arrow(bl, sl), |b| {
                    b.lam("l", bl, |b| {
                        let mb = b.lam("_", bl, |_| sl);
                        let bnil = b.app2(sl_mk, b.c0(bit_nil), b.c0(bit_nil));
                        let step = |b: &Builder<'_>, bctor: u32| {
                            b.lam("t", bl, |b| {
                                b.lam("_ihb", sl, |b| {
                                    let ms = b.lam("_", sl, |_| sl);
                                    let br = b.lam("lo", bl, |b| {
                                        b.lam("hi", bl, |b| {
                                            b.app2(sl_mk, b.app1(bctor, b.var("lo")), b.var("hi"))
                                        })
                                    });
                                    b.apps(srec, &[ms, br, b.apps(b.var("ih"), &[b.var("t")])])
                                })
                            })
                        };
                        b.apps(
                            brec,
                            &[mb, bnil, step(b, bit_0), step(b, bit_1), b.var("l")],
                        )
                    })
                })
            });
            b.lam("n", ct, |b| b.apps(crec, &[mc, cz, cs, b.var("n")]))
        },
    )?;

    // strip_msb : BinPos -> StripMsb (tail_bits, len_minus_1)
    let strip_msb = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(strip_ty)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let st = b.c0(strip_ty);
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let prec = b.c_level(bin.pos_rec, 0);
            let srec = b.c_level(strip_rec, 0);
            b.lam("x", p, |b| {
                let m = b.lam("_", p, |_| st);
                let c1 = b.app2(strip_mk, b.c0(bit_nil), b.c0(count_z));
                let step = |b: &Builder<'_>, bctor: u32| {
                    b.lam("_a", p, |b| {
                        b.lam("ih", st, |b| {
                            let ms = b.lam("_", st, |_| st);
                            let br = b.lam("t", bl, |b| {
                                b.lam("c", ct, |b| {
                                    b.app2(
                                        strip_mk,
                                        b.app1(bctor, b.var("t")),
                                        b.app1(count_s, b.var("c")),
                                    )
                                })
                            });
                            b.apps(srec, &[ms, br, b.var("ih")])
                        })
                    })
                };
                b.apps(prec, &[m, c1, step(b, bit_0), step(b, bit_1), b.var("x")])
            })
        },
    )?;

    // pad_to_bits : Count -> BinPos -> BitList  (LSB-first, pads leading zeros up to n bits)
    let pad_to_bits = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bin.bin_pos), b.c0(bit_list))),
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let crec = b.c_level(count_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let zeros = |b: &Builder<'_>, k: TermHandle| {
                let m = b.lam("_", ct, |_| bl);
                b.apps(
                    crec,
                    &[
                        m,
                        b.c0(bit_nil),
                        b.lam("_j", ct, |b| {
                            b.lam("ihz", bl, |b| b.app1(bit_0, b.var("ihz")))
                        }),
                        k,
                    ],
                )
            };
            let mc = b.lam("_", ct, |_| b.arrow(p, bl));
            let cz = b.lam("_x", p, |b| b.c0(bit_nil));
            let cs = b.lam("k", ct, |b| {
                b.lam("ih", b.arrow(p, bl), |b| {
                    b.lam("x", p, |b| {
                        let mp = b.lam("_", p, |_| bl);
                        let p1 = b.app1(bit_1, zeros(b, b.var("k")));
                        let p0 = b.lam("r", p, |b| {
                            b.lam("_ihp", bl, |b| {
                                b.app1(bit_0, b.apps(b.var("ih"), &[b.var("r")]))
                            })
                        });
                        let px1 = b.lam("r", p, |b| {
                            b.lam("_ihp", bl, |b| {
                                b.app1(bit_1, b.apps(b.var("ih"), &[b.var("r")]))
                            })
                        });
                        b.apps(prec, &[mp, p1, p0, px1, b.var("x")])
                    })
                })
            });
            b.lam("n", ct, |b| b.apps(crec, &[mc, cz, cs, b.var("n")]))
        },
    )?;

    // round_half_even_bits : BitList -> Two -> Two
    //   Given `rem_bits` (LSB-first, length >= 1, so the LAST bit is the half-ULP bit and
    //   all earlier bits are sticky) and `q_is_odd`, returns whether to round up (nearest ties to even).
    //   Helper `rem_info : BitList -> Σ(_ : Two). Two` returns `(half_bit, lower_sticky)`.
    //   Using a 2-field inductive avoids call-by-name Sigma duplication!
    let two_t = arena.insert(Term::Two);
    let rem_info_ty = push_inductive(
        arena,
        declarations,
        PlainData::new(vec![vec![
            PlainField::Payload(two_t),
            PlainField::Payload(two_t),
        ]])?,
    )?;
    let (ri_mk, ri_rec) = (rem_info_ty + 1, rem_info_ty + 2);

    let bitlist_rem_info = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.c0(rem_info_ty)),
        |b| {
            let bl = b.c0(bit_list);
            let ri = b.c0(rem_info_ty);
            let two = b.two();
            let brec = b.c_level(bit_list_rec, 0);
            let rrec = b.c_level(ri_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| ri);
                let cnil = b.app2(ri_mk, b.two_zero(), b.two_zero());
                // B0 t: if t is BNil then (0, 0) else (half(t), sticky(t))
                // B1 t: if t is BNil then (1, 0) else (half(t), 1)
                let step = |b: &Builder<'_>, is_one: bool| {
                    b.lam("t", bl, |b| {
                        b.lam("ih", ri, |b| {
                            let mt = b.lam("_", bl, |_| ri);
                            let t_nil = b.app2(
                                ri_mk,
                                if is_one { b.two_one() } else { b.two_zero() },
                                b.two_zero(),
                            );
                            let t_nonnil = |b: &Builder<'_>| {
                                b.lam("_u", bl, |b| {
                                    b.lam("_ihu", ri, |b| {
                                        if is_one {
                                            let mr = b.lam("_", ri, |_| ri);
                                            let br = b.lam("h", two, |b| {
                                                b.lam("_s", two, |b| {
                                                    b.app2(ri_mk, b.var("h"), b.two_one())
                                                })
                                            });
                                            b.apps(rrec, &[mr, br, b.var("ih")])
                                        } else {
                                            b.var("ih")
                                        }
                                    })
                                })
                            };
                            b.apps(brec, &[mt, t_nil, t_nonnil(b), t_nonnil(b), b.var("t")])
                        })
                    })
                };
                b.apps(brec, &[m, cnil, step(b, false), step(b, true), b.var("l")])
            })
        },
    )?;

    let round_up_pos = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(bin.bin_pos),
                b.arrow(b.c0(bit_list), b.c0(bin.bin_pos)),
            )
        },
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let ri = b.c0(rem_info_ty);
            let two = b.two();
            let prec = b.c_level(bin.pos_rec, 0);
            let rrec = b.c_level(ri_rec, 0);
            b.lam("q", p, |b| {
                b.lam("rem", bl, |b| {
                    let mr = b.lam("_", ri, |_| p);
                    let br = b.lam("h", two, |b| {
                        b.lam("s", two, |b| {
                            let q_odd = b.apps(
                                prec,
                                &[
                                    b.lam("_", p, |_| two),
                                    b.two_one(),
                                    b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                                    b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                                    b.var("q"),
                                ],
                            );
                            let up = two_and(b, b.var("h"), two_or(b, b.var("s"), q_odd));
                            let mp = b.lam("_", two, |_| p);
                            b.case_two(mp, b.var("q"), b.app1(arith.pos_succ, b.var("q")), up)
                        })
                    });
                    b.apps(rrec, &[mr, br, b.app1(bitlist_rem_info, b.var("rem"))])
                })
            })
        },
    )?;

    // 11. ieee_negate, ieee_min, ieee_max
    let ieee_negate = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ieee.ieee_meaning), b.c0(ieee.ieee_meaning)),
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", m, |b| {
                let mm = b.lam("_", m, |_| m);
                let c_fin = b.lam("q", bi, |b| {
                    let mb = b.lam("_", bi, |_| m);
                    b.apps(
                        brec,
                        &[
                            mb,
                            b.c0(ieee.ieee_neg_zero),
                            b.lam("a", p, |b| {
                                b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("a")))
                            }),
                            b.lam("a", p, |b| {
                                b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("a")))
                            }),
                            b.var("q"),
                        ],
                    )
                });
                b.apps(
                    irec,
                    &[
                        mm,
                        b.c0(ieee.ieee_nan),
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_neg_inf),
                        b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                        c_fin,
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let ieee_min = push_def(
        arena,
        declarations,
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(m, b.arrow(m, m))
        },
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            b.lam("x", m, |b| {
                b.lam("y", m, |b| {
                    let cm = b.lam("_", b.two(), |_| m);
                    b.case_two(
                        cm,
                        b.var("y"),
                        b.var("x"),
                        b.app2(ieee.ieee_lt, b.var("x"), b.var("y")),
                    )
                })
            })
        },
    )?;

    let ieee_max = push_def(
        arena,
        declarations,
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            b.arrow(m, b.arrow(m, m))
        },
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            b.lam("x", m, |b| {
                b.lam("y", m, |b| {
                    let cm = b.lam("_", b.two(), |_| m);
                    b.case_two(
                        cm,
                        b.var("y"),
                        b.var("x"),
                        b.app2(ieee.ieee_lt, b.var("y"), b.var("x")),
                    )
                })
            })
        },
    )?;

    // 12. Exact Binary32 -> Binary64 widening on BinPos magnitudes (`widen_mag_32_to_64`)
    //     and exact IEEE-754 Binary64 -> Binary32 narrowing (`narrow_mag_64_to_32`),
    //     using the carry-free `split_bits 7` + `split_bits 4` encoding so `narrow(widen(p)) = NFin p`
    //     proves purely by BitList/SplitBits identities!
    //
    //     For subnormal `q` (`1 <= k <= 23`, `strip_msb q = MkStrip tail lm1` with `lm1 ∈ 0..=22`):
    //       exp64 = 874 + lm1 (in 874..=896); zero_pad = 52 - lm1 (in 30..=52)
    //       widen_sub_table(lm1, tail) = prepend_zeros(52 - lm1, prepend_bits(tail, 874 + lm1))
    let widen_sub_dispatch = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bit_list), b.c0(bin.bin_pos))),
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let crec = b.c_level(count_rec, 0);
            // Unroll 23 exact cases for lm1 = 0..=22!
            fn build_case(
                b: &Builder<'_>,
                bin: BinaryOps,
                ct: TermHandle,
                bl: TermHandle,
                p: TermHandle,
                crec: TermHandle,
                count_z: u32,
                count_s: u32,
                prepend_zeros: u32,
                prepend_bits: u32,
                lm1: u32,
                scrut: TermHandle,
            ) -> TermHandle {
                let exp64 = pos_lit(b, bin, 874 + u128::from(lm1));
                let zpad = count_lit(b, count_z, count_s, 52 - lm1);
                let this_case = b.lam("tail", bl, |b| {
                    b.app2(
                        prepend_zeros,
                        zpad,
                        b.app2(prepend_bits, b.var("tail"), exp64),
                    )
                });
                if lm1 == 22 {
                    return this_case;
                }
                let mc = b.lam("_", ct, |_| b.arrow(bl, p));
                let cs = b.lam("rest", ct, |b| {
                    b.lam("_ih", b.arrow(bl, p), |b| {
                        build_case(
                            b,
                            bin,
                            ct,
                            bl,
                            p,
                            crec,
                            count_z,
                            count_s,
                            prepend_zeros,
                            prepend_bits,
                            lm1 + 1,
                            b.var("rest"),
                        )
                    })
                });
                b.apps(crec, &[mc, this_case, cs, scrut])
            }
            b.lam("lm1", ct, |b| {
                build_case(
                    b,
                    bin,
                    ct,
                    bl,
                    p,
                    crec,
                    count_z,
                    count_s,
                    prepend_zeros,
                    prepend_bits,
                    0,
                    b.var("lm1"),
                )
            })
        },
    )?;

    // Helper: shl4(x) = PX0(PX0(PX0(PX0 x)))
    let shl4 = |b: &Builder<'_>, x: TermHandle| {
        b.app1(
            bin.pos_x0,
            b.app1(bin.pos_x0, b.app1(bin.pos_x0, b.app1(bin.pos_x0, x))),
        )
    };

    let widen_mag = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(bin.bin_pos)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let st = b.c0(strip_ty);
            let srec = b.c_level(split_bits_rec, 0);
            let strec = b.c_level(strip_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let c23 = count_lit(b, count_z, count_s, 23);
            let c29 = count_lit(b, count_z, count_s, 29);
            let c7 = count_lit(b, count_z, count_s, 7);
            let p7 = pos_lit(b, bin, 7);
            let p8 = pos_lit(b, bin, 8);
            b.lam("mag", p, |b| {
                let ms = b.lam("_", sb, |_| p);
                // Subnormal Binary32 (`mag < 2^23`):
                let br_small = b.lam("q", p, |b| {
                    let mst = b.lam("_", st, |_| p);
                    let br = b.lam("tail", bl, |b| {
                        b.lam("lm1", ct, |b| {
                            b.app2(widen_sub_dispatch, b.var("lm1"), b.var("tail"))
                        })
                    });
                    b.apps(strec, &[mst, br, b.app1(strip_msb, b.var("q"))])
                });
                // Normal or out-of-range (`mag = prepend_bits frac23 exp32`):
                let br_full = b.lam("exp32", p, |b| {
                    b.lam("frac23", bl, |b| {
                        let ms7 = b.lam("_", sb, |_| p);
                        // exp32 ∈ 1..=127: exp64 = prepend_bits (pad_to_bits 7 exp32) 7
                        let e_small = b.lam("e7", p, |b| {
                            let exp64 =
                                b.app2(prepend_bits, b.app2(pad_to_bits, c7, b.var("e7")), p7);
                            b.app2(
                                prepend_zeros,
                                c29,
                                b.app2(prepend_bits, b.var("frac23"), exp64),
                            )
                        });
                        // exp32 >= 128: exp32 = prepend_bits low7 hi_e
                        let e_full = b.lam("hi_e", p, |b| {
                            b.lam("low7", bl, |b| {
                                let mp = b.lam("_", p, |_| p);
                                // hi_e = POne (exp32 ∈ 128..=255):
                                let h1 = {
                                    let cm = b.lam("_", b.two(), |_| p);
                                    // If low7 is all 1s (exp32 == 255, out-of-range junk!):
                                    //   exp64 = prepend_bits low7 (shl4 POne)
                                    // Else (exp32 ∈ 128..=254, normal Binary32!):
                                    //   exp64 = prepend_bits low7 8
                                    let norm = b.app2(
                                        prepend_zeros,
                                        c29,
                                        b.app2(
                                            prepend_bits,
                                            b.var("frac23"),
                                            b.app2(prepend_bits, b.var("low7"), p8),
                                        ),
                                    );
                                    let junk = b.app2(
                                        prepend_zeros,
                                        c29,
                                        b.app2(
                                            prepend_bits,
                                            b.var("frac23"),
                                            b.app2(
                                                prepend_bits,
                                                b.var("low7"),
                                                shl4(b, b.c0(bin.pos_one)),
                                            ),
                                        ),
                                    );
                                    b.case_two(
                                        cm,
                                        norm,
                                        junk,
                                        b.app1(bitlist_all_one, b.var("low7")),
                                    )
                                };
                                // hi_e = PX0 r or PX1 r (exp32 >= 256, out-of-range junk!):
                                let h_gt1 = |b: &Builder<'_>, ctor: u32| {
                                    b.lam("r", p, |b| {
                                        b.lam("_ih", p, |b| {
                                            let hi_val = b.app1(ctor, b.var("r"));
                                            let exp64 = b.app2(
                                                prepend_bits,
                                                b.var("low7"),
                                                shl4(b, hi_val),
                                            );
                                            b.app2(
                                                prepend_zeros,
                                                c29,
                                                b.app2(prepend_bits, b.var("frac23"), exp64),
                                            )
                                        })
                                    })
                                };
                                b.apps(
                                    prec,
                                    &[
                                        mp,
                                        h1,
                                        h_gt1(b, bin.pos_x0),
                                        h_gt1(b, bin.pos_x1),
                                        b.var("hi_e"),
                                    ],
                                )
                            })
                        });
                        b.apps(
                            srec,
                            &[ms7, e_small, e_full, b.app2(split_bits, c7, b.var("exp32"))],
                        )
                    })
                });
                b.apps(
                    srec,
                    &[ms, br_small, br_full, b.app2(split_bits, c23, b.var("mag"))],
                )
            })
        },
    )?;

    // Helper: subnormal Binary32 narrowing given `shift` (30..=52) and `frac64` (52 bits)
    let narrow_sub = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(bit_list), b.c0(narrow_ty))),
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let srec = b.c_level(split_bits_rec, 0);
            b.lam("shift", ct, |b| {
                b.lam("frac64", bl, |b| {
                    let sig53 = b.app2(prepend_bits, b.var("frac64"), b.c0(bin.pos_one));
                    let ms = b.lam("_", sb, |_| nr);
                    let br_s = b.lam("_q", p, |b| b.c0(narrow_zero));
                    let br_f = b.lam("q", p, |b| {
                        b.lam("rem", bl, |b| {
                            b.app1(narrow_fin, b.app2(round_up_pos, b.var("q"), b.var("rem")))
                        })
                    });
                    b.apps(
                        srec,
                        &[ms, br_s, br_f, b.app2(split_bits, b.var("shift"), sig53)],
                    )
                })
            })
        },
    )?;

    // Helper: normal Binary32 narrowing given `exp32` (1..=254) and `frac64` (52 bits)
    let narrow_norm = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.arrow(b.c0(bit_list), b.c0(narrow_ty))),
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            let sl = b.c0(sl_ty);
            let slrec = b.c_level(sl_rec, 0);
            let c29 = count_lit(b, count_z, count_s, 29);
            let inf32_mag = pos_lit(b, bin, 0x7f80_0000);
            b.lam("exp32", p, |b| {
                b.lam("frac64", bl, |b| {
                    let msl = b.lam("_", sl, |_| nr);
                    let br = b.lam("rem29", bl, |b| {
                        b.lam("hi23", bl, |b| {
                            let two = b.two();
                            let ri = b.c0(rem_info_ty);
                            let prec = b.c_level(bin.pos_rec, 0);
                            let rrec = b.c_level(ri_rec, 0);
                            let mr = b.lam("_", ri, |_| nr);
                            let rbr = b.lam("h", two, |b| {
                                b.lam("s", two, |b| {
                                    let mag32 = b.app2(prepend_bits, b.var("hi23"), b.var("exp32"));
                                    let q_odd = b.apps(
                                        prec,
                                        &[
                                            b.lam("_", p, |_| two),
                                            b.two_one(),
                                            b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                                            b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                                            mag32,
                                        ],
                                    );
                                    let up = two_and(b, b.var("h"), two_or(b, b.var("s"), q_odd));
                                    let cm = b.lam("_", two, |_| nr);
                                    let inc = b.app1(arith.pos_succ, mag32);
                                    let br_up = b.case_two(
                                        cm,
                                        b.app1(narrow_fin, inc),
                                        b.c0(narrow_inf),
                                        b.app2(bin.pos_eq, inc, inf32_mag),
                                    );
                                    b.case_two(cm, b.app1(narrow_fin, mag32), br_up, up)
                                })
                            });
                            b.apps(rrec, &[mr, rbr, b.app1(bitlist_rem_info, b.var("rem29"))])
                        })
                    });
                    b.apps(
                        slrec,
                        &[msl, br, b.app2(split_bitlist, c29, b.var("frac64"))],
                    )
                })
            })
        },
    )?;

    // narrow_mag : BinPos -> NarrowRes
    //   Dispatches on `split_bits 52 m` -> `SFull exp64 frac64`, then `split_bits 7 exp64` -> `SFull hi64 low7`,
    //   then `split_bits 4 hi64`:
    //   - `SFull top _` (`hi64 >= 16`, out-of-range junk): `NFin (prepend_bits hi23 (prepend_bits low7 top))`
    //   - `SSmall hi4` (`hi64 ∈ 1..=15`, all real Binary64s with exp64 >= 128):
    //       hi4 == 6 (exp64 ∈ 768..=895):
    //         exp64 <= 872 => NZero
    //         exp64 == 873 => if all_zero frac64 then NZero else NFin POne
    //         exp64 ∈ 874..=895 => narrow_sub (926 - exp64) frac64
    //       hi4 == 7 (exp64 ∈ 896..=1023):
    //         low7 all zero (exp64 == 896) => narrow_sub 30 frac64
    //         else (exp64 ∈ 897..=1023) => narrow_norm (bin_to_pos low7) frac64
    //       hi4 == 8 (exp64 ∈ 1024..=1151):
    //         low7 all one (exp64 == 1151) => NInf
    //         else (exp64 ∈ 1024..=1150) => narrow_norm (prepend_bits low7 POne) frac64
    //       hi4 < 6 => NZero; hi4 > 8 => NInf
    let narrow_sub_6 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.arrow(b.c0(bit_list), b.c0(narrow_ty))),
        |b| {
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            let two = b.two();
            let brec = b.c_level(bit_list_rec, 0);
            // 7-bit LSB-first binary decision tree on `low7` (exp64 = 768 + low7):
            //   low7 <= 104 => NZero
            //   low7 == 105 (exp64 = 873) => if all_zero frac64 { NZero } else { NFin POne }
            //   low7 ∈ 106..=127 (exp64 = 874..=895) => narrow_sub (158 - low7) frac64
            fn build_tree(
                b: &Builder<'_>,
                bl: TermHandle,
                nr: TermHandle,
                two: TermHandle,
                brec: TermHandle,
                narrow_zero: u32,
                narrow_fin: u32,
                pos_one: u32,
                bitlist_all_zero: u32,
                narrow_sub: u32,
                count_z: u32,
                count_s: u32,
                depth: u32,
                acc: u32,
                scrut: TermHandle,
            ) -> TermHandle {
                if depth == 7 {
                    if acc == 105 {
                        let cm = b.lam("_", two, |_| nr);
                        return b.case_two(
                            cm,
                            b.app1(narrow_fin, b.c0(pos_one)),
                            b.c0(narrow_zero),
                            b.app1(bitlist_all_zero, b.var("frac64")),
                        );
                    }
                    let shift = count_lit(b, count_z, count_s, 158 - acc);
                    return b.app2(narrow_sub, shift, b.var("frac64"));
                }
                let max_val = acc + (128 - (1u32 << depth));
                if max_val < 105 {
                    return b.c0(narrow_zero);
                }
                let m = b.lam("_", bl, |_| nr);
                let cnil = b.c0(narrow_zero);
                let c0 = b.lam("t", bl, |b| {
                    b.lam("_ih", nr, |b| {
                        build_tree(
                            b,
                            bl,
                            nr,
                            two,
                            brec,
                            narrow_zero,
                            narrow_fin,
                            pos_one,
                            bitlist_all_zero,
                            narrow_sub,
                            count_z,
                            count_s,
                            depth + 1,
                            acc,
                            b.var("t"),
                        )
                    })
                });
                let c1 = b.lam("t", bl, |b| {
                    b.lam("_ih", nr, |b| {
                        build_tree(
                            b,
                            bl,
                            nr,
                            two,
                            brec,
                            narrow_zero,
                            narrow_fin,
                            pos_one,
                            bitlist_all_zero,
                            narrow_sub,
                            count_z,
                            count_s,
                            depth + 1,
                            acc | (1u32 << depth),
                            b.var("t"),
                        )
                    })
                });
                b.apps(brec, &[m, cnil, c0, c1, scrut])
            }
            b.lam("low7", bl, |b| {
                b.lam("frac64", bl, |b| {
                    build_tree(
                        b,
                        bl,
                        nr,
                        two,
                        brec,
                        narrow_zero,
                        narrow_fin,
                        bin.pos_one,
                        bitlist_all_zero,
                        narrow_sub,
                        count_z,
                        count_s,
                        0,
                        0,
                        b.var("low7"),
                    )
                })
            })
        },
    )?;

    // Helper: split `narrow_mag` into named stages (`narrow_after_7`, `narrow_after_52`)
    // so `narrow_widen_mag` rewrites each `split_bits` result via direct `cong`.
    let narrow_after_7 = push_def(
        arena,
        declarations,
        |b| {
            b.arrow(
                b.c0(bin.bin_pos),
                b.arrow(
                    b.c0(bit_list),
                    b.arrow(b.c0(split_bits_ty), b.c0(narrow_ty)),
                ),
            )
        },
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            let nr = b.c0(narrow_ty);
            let sl = b.c0(sl_ty);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let srec = b.c_level(split_bits_rec, 0);
            let slrec = b.c_level(sl_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            let c29 = count_lit(b, count_z, count_s, 29);
            let c30 = count_lit(b, count_z, count_s, 30);
            let c4 = count_lit(b, count_z, count_s, 4);
            let p6 = pos_lit(b, bin, 6);
            let p7 = pos_lit(b, bin, 7);
            let p8 = pos_lit(b, bin, 8);
            b.lam("exp64", p, |b| {
                b.lam("frac64", bl, |b| {
                    b.lam("s7", sb, |b| {
                        let ms7 = b.lam("_", sb, |_| nr);
                        let e7_small = b.lam("_q", p, |b| b.c0(narrow_zero));
                        let e7_full = b.lam("hi64", p, |b| {
                            b.lam("low7", bl, |b| {
                                let ms4 = b.lam("_", sb, |_| nr);
                                let h4_small = b.lam("hi4", p, |b| {
                                    let cm = b.lam("_", two, |_| nr);
                                    let br6 = b.app2(narrow_sub_6, b.var("low7"), b.var("frac64"));
                                    let br7 = {
                                        let mb = b.lam("_", bi, |_| nr);
                                        let b0 = b.app2(narrow_sub, c30, b.var("frac64"));
                                        let bp = b.lam("e32", p, |b| {
                                            b.app2(narrow_norm, b.var("e32"), b.var("frac64"))
                                        });
                                        let bn = b.lam("_", p, |b| b.c0(narrow_zero));
                                        b.apps(
                                            brec,
                                            &[
                                                mb,
                                                b0,
                                                bp,
                                                bn,
                                                b.app1(bitlist_to_bin, b.var("low7")),
                                            ],
                                        )
                                    };
                                    let br8 = b.case_two(
                                        cm,
                                        b.app2(
                                            narrow_norm,
                                            b.app2(prepend_bits, b.var("low7"), b.c0(bin.pos_one)),
                                            b.var("frac64"),
                                        ),
                                        b.c0(narrow_inf),
                                        b.app1(bitlist_all_one, b.var("low7")),
                                    );
                                    let other = b.case_two(
                                        cm,
                                        b.c0(narrow_inf),
                                        b.c0(narrow_zero),
                                        b.app2(bin.pos_lt, b.var("hi4"), p6),
                                    );
                                    let c8 = b.case_two(
                                        cm,
                                        other,
                                        br8,
                                        b.app2(bin.pos_eq, b.var("hi4"), p8),
                                    );
                                    let c7 = b.case_two(
                                        cm,
                                        c8,
                                        br7,
                                        b.app2(bin.pos_eq, b.var("hi4"), p7),
                                    );
                                    b.case_two(cm, c7, br6, b.app2(bin.pos_eq, b.var("hi4"), p6))
                                });
                                let h4_full = b.lam("top", p, |b| {
                                    b.lam("_lo4", bl, |b| {
                                        let msl = b.lam("_", sl, |_| nr);
                                        let br = b.lam("_rem29", bl, |b| {
                                            b.lam("hi23", bl, |b| {
                                                let exp32 = b.app2(
                                                    prepend_bits,
                                                    b.var("low7"),
                                                    b.var("top"),
                                                );
                                                b.app1(
                                                    narrow_fin,
                                                    b.app2(prepend_bits, b.var("hi23"), exp32),
                                                )
                                            })
                                        });
                                        b.apps(
                                            slrec,
                                            &[msl, br, b.app2(split_bitlist, c29, b.var("frac64"))],
                                        )
                                    })
                                });
                                b.apps(
                                    srec,
                                    &[
                                        ms4,
                                        h4_small,
                                        h4_full,
                                        b.app2(split_bits, c4, b.var("hi64")),
                                    ],
                                )
                            })
                        });
                        b.apps(srec, &[ms7, e7_small, e7_full, b.var("s7")])
                    })
                })
            })
        },
    )?;

    let narrow_after_52 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(split_bits_ty), b.c0(narrow_ty)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            let nr = b.c0(narrow_ty);
            let srec = b.c_level(split_bits_rec, 0);
            let c7 = count_lit(b, count_z, count_s, 7);
            b.lam("s52", sb, |b| {
                let ms = b.lam("_", sb, |_| nr);
                let br_small = b.lam("_q", p, |b| b.c0(narrow_zero));
                let br_full = b.lam("exp64", p, |b| {
                    b.lam("frac64", bl, |b| {
                        let e = b.var("exp64");
                        let f = b.var("frac64");
                        b.apps(b.c0(narrow_after_7), &[e, f, b.app2(split_bits, c7, e)])
                    })
                });
                b.apps(srec, &[ms, br_small, br_full, b.var("s52")])
            })
        },
    )?;

    let narrow_mag = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(narrow_ty)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let c52 = count_lit(b, count_z, count_s, 52);
            b.lam("mag", p, |b| {
                b.app1(narrow_after_52, b.app2(split_bits, c52, b.var("mag")))
            })
        },
    )?;

    // 13. ieee_widen_32_to_64 & ieee_narrow_64_to_32 : IeeeMeaning -> IeeeMeaning
    let ieee_widen_32_to_64 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ieee.ieee_meaning), b.c0(ieee.ieee_meaning)),
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", m, |b| {
                let mm = b.lam("_", m, |_| m);
                let c_fin = b.lam("q", bi, |b| {
                    let mb = b.lam("_", bi, |_| m);
                    b.apps(
                        brec,
                        &[
                            mb,
                            b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                            b.lam("a", p, |b| {
                                b.app1(
                                    ieee.ieee_finite,
                                    b.app1(bin.bin_pos_ctor, b.app1(widen_mag, b.var("a"))),
                                )
                            }),
                            b.lam("a", p, |b| {
                                b.app1(
                                    ieee.ieee_finite,
                                    b.app1(bin.bin_neg_ctor, b.app1(widen_mag, b.var("a"))),
                                )
                            }),
                            b.var("q"),
                        ],
                    )
                });
                b.apps(
                    irec,
                    &[
                        mm,
                        b.c0(ieee.ieee_nan),
                        b.c0(ieee.ieee_neg_inf),
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_neg_zero),
                        c_fin,
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    let wrap_narrow_res = push_def(
        arena,
        declarations,
        |b| b.arrow(b.two(), b.arrow(b.c0(narrow_ty), b.c0(ieee.ieee_meaning))),
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            let nr = b.c0(narrow_ty);
            let p = b.c0(bin.bin_pos);
            let two = b.two();
            let nrec = b.c_level(narrow_rec, 0);
            b.lam("neg", two, |b| {
                b.lam("r", nr, |b| {
                    let mn = b.lam("_", nr, |_| m);
                    let cm = b.lam("_", two, |_| m);
                    let cz = b.case_two(
                        cm,
                        b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                        b.c0(ieee.ieee_neg_zero),
                        b.var("neg"),
                    );
                    let ci = b.case_two(
                        cm,
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_neg_inf),
                        b.var("neg"),
                    );
                    let cf = b.lam("a", p, |b| {
                        let cm = b.lam("_", two, |_| m);
                        b.case_two(
                            cm,
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_pos_ctor, b.var("a"))),
                            b.app1(ieee.ieee_finite, b.app1(bin.bin_neg_ctor, b.var("a"))),
                            b.var("neg"),
                        )
                    });
                    b.apps(nrec, &[mn, cz, ci, cf, b.var("r")])
                })
            })
        },
    )?;

    let ieee_narrow_64_to_32 = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(ieee.ieee_meaning), b.c0(ieee.ieee_meaning)),
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", m, |b| {
                let mm = b.lam("_", m, |_| m);
                let c_fin = b.lam("q", bi, |b| {
                    let mb = b.lam("_", bi, |_| m);
                    b.apps(
                        brec,
                        &[
                            mb,
                            b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)),
                            b.lam("a", p, |b| {
                                b.app2(
                                    wrap_narrow_res,
                                    b.two_zero(),
                                    b.app1(narrow_mag, b.var("a")),
                                )
                            }),
                            b.lam("a", p, |b| {
                                b.app2(wrap_narrow_res, b.two_one(), b.app1(narrow_mag, b.var("a")))
                            }),
                            b.var("q"),
                        ],
                    )
                });
                b.apps(
                    irec,
                    &[
                        mm,
                        b.c0(ieee.ieee_nan),
                        b.c0(ieee.ieee_neg_inf),
                        b.c0(ieee.ieee_pos_inf),
                        b.c0(ieee.ieee_neg_zero),
                        c_fin,
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    Some(IeeeBasicOps {
        bit_list,
        bit_nil,
        bit_0,
        bit_1,
        bit_list_rec,
        count,
        count_z,
        count_s,
        count_rec,
        split_bits_ty,
        split_small,
        split_full,
        split_bits_rec,
        split_bits,
        prepend_bits,
        prepend_zeros,
        bitlist_all_zero,
        ieee_negate,
        ieee_min,
        ieee_max,
        ieee_widen_32_to_64,
        ieee_narrow_64_to_32,
        strip_ty,
        strip_mk,
        strip_rec,
        sl_ty,
        sl_mk,
        sl_rec,
        narrow_ty,
        narrow_zero,
        narrow_inf,
        narrow_fin,
        narrow_rec,
        rem_info_ty,
        ri_mk,
        ri_rec,
        strip_msb,
        split_bitlist,
        bitlist_all_one,
        bitlist_to_bin,
        pad_to_bits,
        bitlist_rem_info,
        round_up_pos,
        widen_sub_dispatch,
        widen_mag,
        narrow_sub,
        narrow_norm,
        narrow_after_7,
        narrow_after_52,
        narrow_mag,
        wrap_narrow_res,
    })
}

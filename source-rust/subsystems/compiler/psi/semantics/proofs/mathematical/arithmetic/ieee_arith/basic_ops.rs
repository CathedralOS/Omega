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
        |builder| {
            builder.arrow(
                builder.c0(bit_list),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| builder.arrow(pos_type, pos_type));
                let c_nil = builder.lam("hi", pos_type, |builder| builder.var("hi"));
                let c_0 = builder.lam("_t", bl, |builder| {
                    builder.lam("ih", builder.arrow(pos_type, pos_type), |builder| {
                        builder.lam("hi", pos_type, |builder| {
                            builder.app1(
                                bin.pos_x0,
                                builder.apps(builder.var("ih"), &[builder.var("hi")]),
                            )
                        })
                    })
                });
                let c_1 = builder.lam("_t", bl, |builder| {
                    builder.lam("ih", builder.arrow(pos_type, pos_type), |builder| {
                        builder.lam("hi", pos_type, |builder| {
                            builder.app1(
                                bin.pos_x1,
                                builder.apps(builder.var("ih"), &[builder.var("hi")]),
                            )
                        })
                    })
                });
                builder.apps(rec, &[motive, c_nil, c_0, c_1, builder.var("l")])
            })
        },
    )?;

    // 8. prepend_zeros : Count -> BinPos -> BinPos
    let prepend_zeros = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let rec = builder.c_level(count_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("_", ct, |_| builder.arrow(pos_type, pos_type));
                let cz = builder.lam("x", pos_type, |builder| builder.var("x"));
                let cs = builder.lam("_k", ct, |builder| {
                    builder.lam("ih", builder.arrow(pos_type, pos_type), |builder| {
                        builder.lam("x", pos_type, |builder| {
                            builder.app1(
                                bin.pos_x0,
                                builder.apps(builder.var("ih"), &[builder.var("x")]),
                            )
                        })
                    })
                });
                builder.apps(rec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // 9. split_bits : Count -> BinPos -> SplitBits
    #[rustfmt::skip]
    let split_bits = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(split_bits_ty)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let bl = builder.c0(bit_list);
            let crec = builder.c_level(count_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let srec = builder.c_level(split_bits_rec, 0);
            let mc = builder.lam("_", ct, |_| builder.arrow(pos_type, sb));
            let cz = builder.lam("x", pos_type, |builder| {
                builder.app2(split_full, builder.var("x"), builder.c0(bit_nil))
            });
            let cs = builder.lam("_k", ct, |builder| {
                builder.lam("ih", builder.arrow(pos_type, sb), |builder| {
                    builder.lam("x", pos_type, |builder| {
                        let mp = builder.lam("_", pos_type, |_| sb);
                        let p1 = builder.app1(split_small, builder.c0(bin.pos_one));
                        let step = |builder: &Builder<'_>, bit1: bool| {
                            let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                            let bctor = if bit1 { bit_1 } else { bit_0 };
                            builder.lam("r", pos_type, |builder| {
                                builder.lam("_ihp", sb, |builder| {
                                    let ms = builder.lam("_", sb, |_| sb);
                                    let br_s = builder.lam("q", pos_type, |builder| {
                                        builder.app1(
                                            split_small,
                                            builder.app1(pctor, builder.var("q")),
                                        )
                                    });
                                    let br_f = builder.lam("hi", pos_type, |builder| {
                                        builder.lam("lo", bl, |builder| {
                                            builder.app2(
                                                split_full,
                                                builder.var("hi"),
                                                builder.app1(bctor, builder.var("lo")),
                                            )
                                        })
                                    });
                                    builder.apps(
                                        srec,
                                        &[
                                            ms,
                                            br_s,
                                            br_f,
                                            builder.apps(builder.var("ih"), &[builder.var("r")]),
                                        ],
                                    )
                                })
                            })
                        };
                        builder.apps(
                            prec,
                            &[
                                mp,
                                p1,
                                step(builder, false),
                                step(builder, true),
                                builder.var("x"),
                            ],
                        )
                    })
                })
            });
            builder.lam("n", ct, |builder| {
                builder.apps(crec, &[mc, cz, cs, builder.var("n")])
            })
        },
    )?;

    // 10. bitlist_all_zero, bitlist_all_one, bitlist_to_pos_opt (only nonzero)
    let bitlist_all_zero = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bit_list), builder.two()),
        |builder| {
            let bl = builder.c0(bit_list);
            let two = builder.two();
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| two);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.two_one(),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("ih", two, |builder| builder.var("ih"))
                        }),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("_ih", two, |builder| builder.two_zero())
                        }),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    let bitlist_all_one = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bit_list), builder.two()),
        |builder| {
            let bl = builder.c0(bit_list);
            let two = builder.two();
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| two);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.two_one(),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("_ih", two, |builder| builder.two_zero())
                        }),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("ih", two, |builder| builder.var("ih"))
                        }),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    // bitlist_to_bin : BitList -> BinInt
    let bitlist_to_bin = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bit_list), builder.c0(bin.bin_int)),
        |builder| {
            let bl = builder.c0(bit_list);
            let bi = builder.c0(bin.bin_int);
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| bi);
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.c0(bin.bin_zero),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("ih", bi, |builder| {
                                builder.app1(arith.bin_double, builder.var("ih"))
                            })
                        }),
                        builder.lam("_t", bl, |builder| {
                            builder.lam("ih", bi, |builder| {
                                builder.app1(arith.bin_odd, builder.var("ih"))
                            })
                        }),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    // split_bitlist : Count -> BitList -> SplitList (low_n, hi_rest)
    #[rustfmt::skip]
    let split_bitlist = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bit_list), builder.c0(sl_ty)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let sl = builder.c0(sl_ty);
            let crec = builder.c_level(count_rec, 0);
            let brec = builder.c_level(bit_list_rec, 0);
            let srec = builder.c_level(sl_rec, 0);
            let mc = builder.lam("_", ct, |_| builder.arrow(bl, sl));
            let cz = builder.lam("l", bl, |builder| {
                builder.app2(sl_mk, builder.c0(bit_nil), builder.var("l"))
            });
            let cs = builder.lam("_k", ct, |builder| {
                builder.lam("ih", builder.arrow(bl, sl), |builder| {
                    builder.lam("l", bl, |builder| {
                        let mb = builder.lam("_", bl, |_| sl);
                        let bnil = builder.app2(sl_mk, builder.c0(bit_nil), builder.c0(bit_nil));
                        let step = |builder: &Builder<'_>, bctor: u32| {
                            builder.lam("t", bl, |builder| {
                                builder.lam("_ihb", sl, |builder| {
                                    let ms = builder.lam("_", sl, |_| sl);
                                    let br = builder.lam("lo", bl, |builder| {
                                        builder.lam("hi", bl, |builder| {
                                            builder.app2(
                                                sl_mk,
                                                builder.app1(bctor, builder.var("lo")),
                                                builder.var("hi"),
                                            )
                                        })
                                    });
                                    builder.apps(
                                        srec,
                                        &[
                                            ms,
                                            br,
                                            builder.apps(builder.var("ih"), &[builder.var("t")]),
                                        ],
                                    )
                                })
                            })
                        };
                        builder.apps(
                            brec,
                            &[
                                mb,
                                bnil,
                                step(builder, bit_0),
                                step(builder, bit_1),
                                builder.var("l"),
                            ],
                        )
                    })
                })
            });
            builder.lam("n", ct, |builder| {
                builder.apps(crec, &[mc, cz, cs, builder.var("n")])
            })
        },
    )?;

    // strip_msb : BinPos -> StripMsb (tail_bits, len_minus_1)
    #[rustfmt::skip]
    let strip_msb = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(strip_ty)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let st = builder.c0(strip_ty);
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let prec = builder.c_level(bin.pos_rec, 0);
            let srec = builder.c_level(strip_rec, 0);
            builder.lam("x", pos_type, |builder| {
                let motive = builder.lam("_", pos_type, |_| st);
                let c1 = builder.app2(strip_mk, builder.c0(bit_nil), builder.c0(count_z));
                let step = |builder: &Builder<'_>, bctor: u32| {
                    builder.lam("_a", pos_type, |builder| {
                        builder.lam("ih", st, |builder| {
                            let ms = builder.lam("_", st, |_| st);
                            let br = builder.lam("t", bl, |builder| {
                                builder.lam("c", ct, |builder| {
                                    builder.app2(
                                        strip_mk,
                                        builder.app1(bctor, builder.var("t")),
                                        builder.app1(count_s, builder.var("c")),
                                    )
                                })
                            });
                            builder.apps(srec, &[ms, br, builder.var("ih")])
                        })
                    })
                };
                builder.apps(
                    prec,
                    &[
                        motive,
                        c1,
                        step(builder, bit_0),
                        step(builder, bit_1),
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    // pad_to_bits : Count -> BinPos -> BitList  (LSB-first, pads leading zeros up to n bits)
    #[rustfmt::skip]
    let pad_to_bits = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bin.bin_pos), builder.c0(bit_list)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let crec = builder.c_level(count_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let zeros = |builder: &Builder<'_>, k: TermHandle| {
                let motive = builder.lam("_", ct, |_| bl);
                builder.apps(
                    crec,
                    &[
                        motive,
                        builder.c0(bit_nil),
                        builder.lam("_j", ct, |builder| {
                            builder
                                .lam("ihz", bl, |builder| builder.app1(bit_0, builder.var("ihz")))
                        }),
                        k,
                    ],
                )
            };
            let mc = builder.lam("_", ct, |_| builder.arrow(pos_type, bl));
            let cz = builder.lam("_x", pos_type, |builder| builder.c0(bit_nil));
            let cs = builder.lam("k", ct, |builder| {
                builder.lam("ih", builder.arrow(pos_type, bl), |builder| {
                    builder.lam("x", pos_type, |builder| {
                        let mp = builder.lam("_", pos_type, |_| bl);
                        let p1 = builder.app1(bit_1, zeros(builder, builder.var("k")));
                        let p0 = builder.lam("r", pos_type, |builder| {
                            builder.lam("_ihp", bl, |builder| {
                                builder.app1(
                                    bit_0,
                                    builder.apps(builder.var("ih"), &[builder.var("r")]),
                                )
                            })
                        });
                        let px1 = builder.lam("r", pos_type, |builder| {
                            builder.lam("_ihp", bl, |builder| {
                                builder.app1(
                                    bit_1,
                                    builder.apps(builder.var("ih"), &[builder.var("r")]),
                                )
                            })
                        });
                        builder.apps(prec, &[mp, p1, p0, px1, builder.var("x")])
                    })
                })
            });
            builder.lam("n", ct, |builder| {
                builder.apps(crec, &[mc, cz, cs, builder.var("n")])
            })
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

    #[rustfmt::skip]
    let bitlist_rem_info = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bit_list), builder.c0(rem_info_ty)),
        |builder| {
            let bl = builder.c0(bit_list);
            let ri = builder.c0(rem_info_ty);
            let two = builder.two();
            let brec = builder.c_level(bit_list_rec, 0);
            let rrec = builder.c_level(ri_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| ri);
                let cnil = builder.app2(ri_mk, builder.two_zero(), builder.two_zero());
                // B0 t: if t is BNil then (0, 0) else (half(t), sticky(t))
                // B1 t: if t is BNil then (1, 0) else (half(t), 1)
                let step = |builder: &Builder<'_>, is_one: bool| {
                    builder.lam("t", bl, |builder| {
                        builder.lam("ih", ri, |builder| {
                            let mt = builder.lam("_", bl, |_| ri);
                            let t_nil = builder.app2(
                                ri_mk,
                                if is_one {
                                    builder.two_one()
                                } else {
                                    builder.two_zero()
                                },
                                builder.two_zero(),
                            );
                            let t_nonnil = |builder: &Builder<'_>| {
                                builder.lam("_u", bl, |builder| {
                                    builder.lam("_ihu", ri, |builder| {
                                        if is_one {
                                            let mr = builder.lam("_", ri, |_| ri);
                                            let br = builder.lam("h", two, |builder| {
                                                builder.lam("_s", two, |builder| {
                                                    builder.app2(
                                                        ri_mk,
                                                        builder.var("h"),
                                                        builder.two_one(),
                                                    )
                                                })
                                            });
                                            builder.apps(rrec, &[mr, br, builder.var("ih")])
                                        } else {
                                            builder.var("ih")
                                        }
                                    })
                                })
                            };
                            builder.apps(
                                brec,
                                &[
                                    mt,
                                    t_nil,
                                    t_nonnil(builder),
                                    t_nonnil(builder),
                                    builder.var("t"),
                                ],
                            )
                        })
                    })
                };
                builder.apps(
                    brec,
                    &[
                        motive,
                        cnil,
                        step(builder, false),
                        step(builder, true),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    #[rustfmt::skip]
    let round_up_pos = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin.bin_pos),
                builder.arrow(builder.c0(bit_list), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let ri = builder.c0(rem_info_ty);
            let two = builder.two();
            let prec = builder.c_level(bin.pos_rec, 0);
            let rrec = builder.c_level(ri_rec, 0);
            builder.lam("q", pos_type, |builder| {
                builder.lam("rem", bl, |builder| {
                    let mr = builder.lam("_", ri, |_| pos_type);
                    let br = builder.lam("h", two, |builder| {
                        builder.lam("s", two, |builder| {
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
                                    builder.var("q"),
                                ],
                            );
                            let up = two_and(
                                builder,
                                builder.var("h"),
                                two_or(builder, builder.var("s"), q_odd),
                            );
                            let mp = builder.lam("_", two, |_| pos_type);
                            builder.case_two(
                                mp,
                                builder.var("q"),
                                builder.app1(arith.pos_succ, builder.var("q")),
                                up,
                            )
                        })
                    });
                    builder.apps(
                        rrec,
                        &[mr, br, builder.app1(bitlist_rem_info, builder.var("rem"))],
                    )
                })
            })
        },
    )?;

    // 11. ieee_negate, ieee_min, ieee_max
    let ieee_negate = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ieee.ieee_meaning), builder.c0(ieee.ieee_meaning)),
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", meaning_type, |builder| {
                let mm = builder.lam("_", meaning_type, |_| meaning_type);
                let c_fin = builder.lam("q", bi, |builder| {
                    let mb = builder.lam("_", bi, |_| meaning_type);
                    builder.apps(
                        brec,
                        &[
                            mb,
                            builder.c0(ieee.ieee_neg_zero),
                            builder.lam("a", pos_type, |builder| {
                                builder.app1(
                                    ieee.ieee_finite,
                                    builder.app1(bin.bin_neg_ctor, builder.var("a")),
                                )
                            }),
                            builder.lam("a", pos_type, |builder| {
                                builder.app1(
                                    ieee.ieee_finite,
                                    builder.app1(bin.bin_pos_ctor, builder.var("a")),
                                )
                            }),
                            builder.var("q"),
                        ],
                    )
                });
                builder.apps(
                    irec,
                    &[
                        mm,
                        builder.c0(ieee.ieee_nan),
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                        c_fin,
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let ieee_min = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type))
        },
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("x", meaning_type, |builder| {
                builder.lam("y", meaning_type, |builder| {
                    let cm = builder.lam("_", builder.two(), |_| meaning_type);
                    builder.case_two(
                        cm,
                        builder.var("y"),
                        builder.var("x"),
                        builder.app2(ieee.ieee_lt, builder.var("x"), builder.var("y")),
                    )
                })
            })
        },
    )?;

    let ieee_max = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.arrow(meaning_type, builder.arrow(meaning_type, meaning_type))
        },
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.lam("x", meaning_type, |builder| {
                builder.lam("y", meaning_type, |builder| {
                    let cm = builder.lam("_", builder.two(), |_| meaning_type);
                    builder.case_two(
                        cm,
                        builder.var("y"),
                        builder.var("x"),
                        builder.app2(ieee.ieee_lt, builder.var("y"), builder.var("x")),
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
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bit_list), builder.c0(bin.bin_pos)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let crec = builder.c_level(count_rec, 0);
            // Unroll 23 exact cases for lm1 = 0..=22!
            fn build_case(
                builder: &Builder<'_>,
                bin: BinaryOps,
                ct: TermHandle,
                bl: TermHandle,
                pos_type: TermHandle,
                crec: TermHandle,
                count_z: u32,
                count_s: u32,
                prepend_zeros: u32,
                prepend_bits: u32,
                lm1: u32,
                scrut: TermHandle,
            ) -> TermHandle {
                let exp64 = pos_lit(builder, bin, 874 + u128::from(lm1));
                let zpad = count_lit(builder, count_z, count_s, 52 - lm1);
                let this_case = builder.lam("tail", bl, |builder| {
                    builder.app2(
                        prepend_zeros,
                        zpad,
                        builder.app2(prepend_bits, builder.var("tail"), exp64),
                    )
                });
                if lm1 == 22 {
                    return this_case;
                }
                let mc = builder.lam("_", ct, |_| builder.arrow(bl, pos_type));
                let cs = builder.lam("rest", ct, |builder| {
                    builder.lam("_ih", builder.arrow(bl, pos_type), |builder| {
                        build_case(
                            builder,
                            bin,
                            ct,
                            bl,
                            pos_type,
                            crec,
                            count_z,
                            count_s,
                            prepend_zeros,
                            prepend_bits,
                            lm1 + 1,
                            builder.var("rest"),
                        )
                    })
                });
                builder.apps(crec, &[mc, this_case, cs, scrut])
            }
            builder.lam("lm1", ct, |builder| {
                build_case(
                    builder,
                    bin,
                    ct,
                    bl,
                    pos_type,
                    crec,
                    count_z,
                    count_s,
                    prepend_zeros,
                    prepend_bits,
                    0,
                    builder.var("lm1"),
                )
            })
        },
    )?;

    // Helper: shl4(x) = PX0(PX0(PX0(PX0 x)))
    let shl4 = |builder: &Builder<'_>, x: TermHandle| {
        builder.app1(
            bin.pos_x0,
            builder.app1(
                bin.pos_x0,
                builder.app1(bin.pos_x0, builder.app1(bin.pos_x0, x)),
            ),
        )
    };

    #[rustfmt::skip]
    let widen_mag = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(bin.bin_pos)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let st = builder.c0(strip_ty);
            let srec = builder.c_level(split_bits_rec, 0);
            let strec = builder.c_level(strip_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let c23 = count_lit(builder, count_z, count_s, 23);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let c7 = count_lit(builder, count_z, count_s, 7);
            let p7 = pos_lit(builder, bin, 7);
            let p8 = pos_lit(builder, bin, 8);
            builder.lam("mag", pos_type, |builder| {
                let ms = builder.lam("_", sb, |_| pos_type);
                // Subnormal Binary32 (`mag < 2^23`):
                let br_small = builder.lam("q", pos_type, |builder| {
                    let mst = builder.lam("_", st, |_| pos_type);
                    let br = builder.lam("tail", bl, |builder| {
                        builder.lam("lm1", ct, |builder| {
                            builder.app2(
                                widen_sub_dispatch,
                                builder.var("lm1"),
                                builder.var("tail"),
                            )
                        })
                    });
                    builder.apps(strec, &[mst, br, builder.app1(strip_msb, builder.var("q"))])
                });
                // Normal or out-of-range (`mag = prepend_bits frac23 exp32`):
                let br_full = builder.lam("exp32", pos_type, |builder| {
                    builder.lam("frac23", bl, |builder| {
                        let ms7 = builder.lam("_", sb, |_| pos_type);
                        // exp32 ∈ 1..=127: exp64 = prepend_bits (pad_to_bits 7 exp32) 7
                        let e_small = builder.lam("e7", pos_type, |builder| {
                            let exp64 = builder.app2(
                                prepend_bits,
                                builder.app2(pad_to_bits, c7, builder.var("e7")),
                                p7,
                            );
                            builder.app2(
                                prepend_zeros,
                                c29,
                                builder.app2(prepend_bits, builder.var("frac23"), exp64),
                            )
                        });
                        // exp32 >= 128: exp32 = prepend_bits low7 hi_e
                        let e_full = builder.lam("hi_e", pos_type, |builder| {
                            builder.lam("low7", bl, |builder| {
                                let mp = builder.lam("_", pos_type, |_| pos_type);
                                // hi_e = POne (exp32 ∈ 128..=255):
                                let h1 = {
                                    let cm = builder.lam("_", builder.two(), |_| pos_type);
                                    // If low7 is all 1s (exp32 == 255, out-of-range junk!):
                                    //   exp64 = prepend_bits low7 (shl4 POne)
                                    // Else (exp32 ∈ 128..=254, normal Binary32!):
                                    //   exp64 = prepend_bits low7 8
                                    let norm = builder.app2(
                                        prepend_zeros,
                                        c29,
                                        builder.app2(
                                            prepend_bits,
                                            builder.var("frac23"),
                                            builder.app2(prepend_bits, builder.var("low7"), p8),
                                        ),
                                    );
                                    let junk = builder.app2(
                                        prepend_zeros,
                                        c29,
                                        builder.app2(
                                            prepend_bits,
                                            builder.var("frac23"),
                                            builder.app2(
                                                prepend_bits,
                                                builder.var("low7"),
                                                shl4(builder, builder.c0(bin.pos_one)),
                                            ),
                                        ),
                                    );
                                    builder.case_two(
                                        cm,
                                        norm,
                                        junk,
                                        builder.app1(bitlist_all_one, builder.var("low7")),
                                    )
                                };
                                // hi_e = PX0 r or PX1 r (exp32 >= 256, out-of-range junk!):
                                let h_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                    builder.lam("r", pos_type, |builder| {
                                        builder.lam("_ih", pos_type, |builder| {
                                            let hi_val = builder.app1(ctor, builder.var("r"));
                                            let exp64 = builder.app2(
                                                prepend_bits,
                                                builder.var("low7"),
                                                shl4(builder, hi_val),
                                            );
                                            builder.app2(
                                                prepend_zeros,
                                                c29,
                                                builder.app2(
                                                    prepend_bits,
                                                    builder.var("frac23"),
                                                    exp64,
                                                ),
                                            )
                                        })
                                    })
                                };
                                builder.apps(
                                    prec,
                                    &[
                                        mp,
                                        h1,
                                        h_gt1(builder, bin.pos_x0),
                                        h_gt1(builder, bin.pos_x1),
                                        builder.var("hi_e"),
                                    ],
                                )
                            })
                        });
                        builder.apps(
                            srec,
                            &[
                                ms7,
                                e_small,
                                e_full,
                                builder.app2(split_bits, c7, builder.var("exp32")),
                            ],
                        )
                    })
                });
                builder.apps(
                    srec,
                    &[
                        ms,
                        br_small,
                        br_full,
                        builder.app2(split_bits, c23, builder.var("mag")),
                    ],
                )
            })
        },
    )?;

    // Helper: subnormal Binary32 narrowing given `shift` (30..=52) and `frac64` (52 bits)
    let narrow_sub = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(bit_list), builder.c0(narrow_ty)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let srec = builder.c_level(split_bits_rec, 0);
            builder.lam("shift", ct, |builder| {
                builder.lam("frac64", bl, |builder| {
                    let sig53 =
                        builder.app2(prepend_bits, builder.var("frac64"), builder.c0(bin.pos_one));
                    let ms = builder.lam("_", sb, |_| nr);
                    let br_s = builder.lam("_q", pos_type, |builder| builder.c0(narrow_zero));
                    let br_f = builder.lam("q", pos_type, |builder| {
                        builder.lam("rem", bl, |builder| {
                            builder.app1(
                                narrow_fin,
                                builder.app2(round_up_pos, builder.var("q"), builder.var("rem")),
                            )
                        })
                    });
                    builder.apps(
                        srec,
                        &[
                            ms,
                            br_s,
                            br_f,
                            builder.app2(split_bits, builder.var("shift"), sig53),
                        ],
                    )
                })
            })
        },
    )?;

    // Helper: normal Binary32 narrowing given `exp32` (1..=254) and `frac64` (52 bits)
    #[rustfmt::skip]
    let narrow_norm = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin.bin_pos),
                builder.arrow(builder.c0(bit_list), builder.c0(narrow_ty)),
            )
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            let sl = builder.c0(sl_ty);
            let slrec = builder.c_level(sl_rec, 0);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let inf32_mag = pos_lit(builder, bin, 0x7f80_0000);
            builder.lam("exp32", pos_type, |builder| {
                builder.lam("frac64", bl, |builder| {
                    let msl = builder.lam("_", sl, |_| nr);
                    let br = builder.lam("rem29", bl, |builder| {
                        builder.lam("hi23", bl, |builder| {
                            let two = builder.two();
                            let ri = builder.c0(rem_info_ty);
                            let prec = builder.c_level(bin.pos_rec, 0);
                            let rrec = builder.c_level(ri_rec, 0);
                            let mr = builder.lam("_", ri, |_| nr);
                            let rbr = builder.lam("h", two, |builder| {
                                builder.lam("s", two, |builder| {
                                    let mag32 = builder.app2(
                                        prepend_bits,
                                        builder.var("hi23"),
                                        builder.var("exp32"),
                                    );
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
                                            mag32,
                                        ],
                                    );
                                    let up = two_and(
                                        builder,
                                        builder.var("h"),
                                        two_or(builder, builder.var("s"), q_odd),
                                    );
                                    let cm = builder.lam("_", two, |_| nr);
                                    let inc = builder.app1(arith.pos_succ, mag32);
                                    let br_up = builder.case_two(
                                        cm,
                                        builder.app1(narrow_fin, inc),
                                        builder.c0(narrow_inf),
                                        builder.app2(bin.pos_eq, inc, inf32_mag),
                                    );
                                    builder.case_two(cm, builder.app1(narrow_fin, mag32), br_up, up)
                                })
                            });
                            builder.apps(
                                rrec,
                                &[
                                    mr,
                                    rbr,
                                    builder.app1(bitlist_rem_info, builder.var("rem29")),
                                ],
                            )
                        })
                    });
                    builder.apps(
                        slrec,
                        &[
                            msl,
                            br,
                            builder.app2(split_bitlist, c29, builder.var("frac64")),
                        ],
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
        |builder| {
            builder.arrow(
                builder.c0(bit_list),
                builder.arrow(builder.c0(bit_list), builder.c0(narrow_ty)),
            )
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            let two = builder.two();
            let brec = builder.c_level(bit_list_rec, 0);
            // 7-bit LSB-first binary decision tree on `low7` (exp64 = 768 + low7):
            //   low7 <= 104 => NZero
            //   low7 == 105 (exp64 = 873) => if all_zero frac64 { NZero } else { NFin POne }
            //   low7 ∈ 106..=127 (exp64 = 874..=895) => narrow_sub (158 - low7) frac64
            fn build_tree(
                builder: &Builder<'_>,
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
                        let cm = builder.lam("_", two, |_| nr);
                        return builder.case_two(
                            cm,
                            builder.app1(narrow_fin, builder.c0(pos_one)),
                            builder.c0(narrow_zero),
                            builder.app1(bitlist_all_zero, builder.var("frac64")),
                        );
                    }
                    let shift = count_lit(builder, count_z, count_s, 158 - acc);
                    return builder.app2(narrow_sub, shift, builder.var("frac64"));
                }
                let max_val = acc + (128 - (1u32 << depth));
                if max_val < 105 {
                    return builder.c0(narrow_zero);
                }
                let motive = builder.lam("_", bl, |_| nr);
                let cnil = builder.c0(narrow_zero);
                let c0 = builder.lam("t", bl, |builder| {
                    builder.lam("_ih", nr, |builder| {
                        build_tree(
                            builder,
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
                            builder.var("t"),
                        )
                    })
                });
                let c1 = builder.lam("t", bl, |builder| {
                    builder.lam("_ih", nr, |builder| {
                        build_tree(
                            builder,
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
                            builder.var("t"),
                        )
                    })
                });
                builder.apps(brec, &[motive, cnil, c0, c1, scrut])
            }
            builder.lam("low7", bl, |builder| {
                builder.lam("frac64", bl, |builder| {
                    build_tree(
                        builder,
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
                        builder.var("low7"),
                    )
                })
            })
        },
    )?;

    // Helper: split `narrow_mag` into named stages (`narrow_after_7`, `narrow_after_52`)
    // so `narrow_widen_mag` rewrites each `split_bits` result via direct `cong`.
    #[rustfmt::skip]
    let narrow_after_7 = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bin.bin_pos),
                builder.arrow(
                    builder.c0(bit_list),
                    builder.arrow(builder.c0(split_bits_ty), builder.c0(narrow_ty)),
                ),
            )
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            let nr = builder.c0(narrow_ty);
            let sl = builder.c0(sl_ty);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let srec = builder.c_level(split_bits_rec, 0);
            let slrec = builder.c_level(sl_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let c30 = count_lit(builder, count_z, count_s, 30);
            let c4 = count_lit(builder, count_z, count_s, 4);
            let p6 = pos_lit(builder, bin, 6);
            let p7 = pos_lit(builder, bin, 7);
            let p8 = pos_lit(builder, bin, 8);
            builder.lam("exp64", pos_type, |builder| {
                builder.lam("frac64", bl, |builder| {
                    builder.lam("s7", sb, |builder| {
                        let ms7 = builder.lam("_", sb, |_| nr);
                        let e7_small =
                            builder.lam("_q", pos_type, |builder| builder.c0(narrow_zero));
                        let e7_full = builder.lam("hi64", pos_type, |builder| {
                            builder.lam("low7", bl, |builder| {
                                let ms4 = builder.lam("_", sb, |_| nr);
                                let h4_small = builder.lam("hi4", pos_type, |builder| {
                                    let cm = builder.lam("_", two, |_| nr);
                                    let br6 = builder.app2(
                                        narrow_sub_6,
                                        builder.var("low7"),
                                        builder.var("frac64"),
                                    );
                                    let br7 = {
                                        let mb = builder.lam("_", bi, |_| nr);
                                        let b0 =
                                            builder.app2(narrow_sub, c30, builder.var("frac64"));
                                        let bp = builder.lam("e32", pos_type, |builder| {
                                            builder.app2(
                                                narrow_norm,
                                                builder.var("e32"),
                                                builder.var("frac64"),
                                            )
                                        });
                                        let bn = builder
                                            .lam("_", pos_type, |builder| builder.c0(narrow_zero));
                                        builder.apps(
                                            brec,
                                            &[
                                                mb,
                                                b0,
                                                bp,
                                                bn,
                                                builder.app1(bitlist_to_bin, builder.var("low7")),
                                            ],
                                        )
                                    };
                                    let br8 = builder.case_two(
                                        cm,
                                        builder.app2(
                                            narrow_norm,
                                            builder.app2(
                                                prepend_bits,
                                                builder.var("low7"),
                                                builder.c0(bin.pos_one),
                                            ),
                                            builder.var("frac64"),
                                        ),
                                        builder.c0(narrow_inf),
                                        builder.app1(bitlist_all_one, builder.var("low7")),
                                    );
                                    let other = builder.case_two(
                                        cm,
                                        builder.c0(narrow_inf),
                                        builder.c0(narrow_zero),
                                        builder.app2(bin.pos_lt, builder.var("hi4"), p6),
                                    );
                                    let c8 = builder.case_two(
                                        cm,
                                        other,
                                        br8,
                                        builder.app2(bin.pos_eq, builder.var("hi4"), p8),
                                    );
                                    let c7 = builder.case_two(
                                        cm,
                                        c8,
                                        br7,
                                        builder.app2(bin.pos_eq, builder.var("hi4"), p7),
                                    );
                                    builder.case_two(
                                        cm,
                                        c7,
                                        br6,
                                        builder.app2(bin.pos_eq, builder.var("hi4"), p6),
                                    )
                                });
                                let h4_full = builder.lam("top", pos_type, |builder| {
                                    builder.lam("_lo4", bl, |builder| {
                                        let msl = builder.lam("_", sl, |_| nr);
                                        let br = builder.lam("_rem29", bl, |builder| {
                                            builder.lam("hi23", bl, |builder| {
                                                let exp32 = builder.app2(
                                                    prepend_bits,
                                                    builder.var("low7"),
                                                    builder.var("top"),
                                                );
                                                builder.app1(
                                                    narrow_fin,
                                                    builder.app2(
                                                        prepend_bits,
                                                        builder.var("hi23"),
                                                        exp32,
                                                    ),
                                                )
                                            })
                                        });
                                        builder.apps(
                                            slrec,
                                            &[
                                                msl,
                                                br,
                                                builder.app2(
                                                    split_bitlist,
                                                    c29,
                                                    builder.var("frac64"),
                                                ),
                                            ],
                                        )
                                    })
                                });
                                builder.apps(
                                    srec,
                                    &[
                                        ms4,
                                        h4_small,
                                        h4_full,
                                        builder.app2(split_bits, c4, builder.var("hi64")),
                                    ],
                                )
                            })
                        });
                        builder.apps(srec, &[ms7, e7_small, e7_full, builder.var("s7")])
                    })
                })
            })
        },
    )?;

    let narrow_after_52 = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(split_bits_ty), builder.c0(narrow_ty)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            let nr = builder.c0(narrow_ty);
            let srec = builder.c_level(split_bits_rec, 0);
            let c7 = count_lit(builder, count_z, count_s, 7);
            builder.lam("s52", sb, |builder| {
                let ms = builder.lam("_", sb, |_| nr);
                let br_small = builder.lam("_q", pos_type, |builder| builder.c0(narrow_zero));
                let br_full = builder.lam("exp64", pos_type, |builder| {
                    builder.lam("frac64", bl, |builder| {
                        let exp64_term = builder.var("exp64");
                        let frac64_term = builder.var("frac64");
                        builder.apps(
                            builder.c0(narrow_after_7),
                            &[
                                exp64_term,
                                frac64_term,
                                builder.app2(split_bits, c7, exp64_term),
                            ],
                        )
                    })
                });
                builder.apps(srec, &[ms, br_small, br_full, builder.var("s52")])
            })
        },
    )?;

    let narrow_mag = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(narrow_ty)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let c52 = count_lit(builder, count_z, count_s, 52);
            builder.lam("mag", pos_type, |builder| {
                builder.app1(
                    narrow_after_52,
                    builder.app2(split_bits, c52, builder.var("mag")),
                )
            })
        },
    )?;

    // 13. ieee_widen_32_to_64 & ieee_narrow_64_to_32 : IeeeMeaning -> IeeeMeaning
    let ieee_widen_32_to_64 = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ieee.ieee_meaning), builder.c0(ieee.ieee_meaning)),
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", meaning_type, |builder| {
                let mm = builder.lam("_", meaning_type, |_| meaning_type);
                let c_fin = builder.lam("q", bi, |builder| {
                    let mb = builder.lam("_", bi, |_| meaning_type);
                    builder.apps(
                        brec,
                        &[
                            mb,
                            builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                            builder.lam("a", pos_type, |builder| {
                                builder.app1(
                                    ieee.ieee_finite,
                                    builder.app1(
                                        bin.bin_pos_ctor,
                                        builder.app1(widen_mag, builder.var("a")),
                                    ),
                                )
                            }),
                            builder.lam("a", pos_type, |builder| {
                                builder.app1(
                                    ieee.ieee_finite,
                                    builder.app1(
                                        bin.bin_neg_ctor,
                                        builder.app1(widen_mag, builder.var("a")),
                                    ),
                                )
                            }),
                            builder.var("q"),
                        ],
                    )
                });
                builder.apps(
                    irec,
                    &[
                        mm,
                        builder.c0(ieee.ieee_nan),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_neg_zero),
                        c_fin,
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    let wrap_narrow_res = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.two(),
                builder.arrow(builder.c0(narrow_ty), builder.c0(ieee.ieee_meaning)),
            )
        },
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let nr = builder.c0(narrow_ty);
            let pos_type = builder.c0(bin.bin_pos);
            let two = builder.two();
            let nrec = builder.c_level(narrow_rec, 0);
            builder.lam("neg", two, |builder| {
                builder.lam("r", nr, |builder| {
                    let mn = builder.lam("_", nr, |_| meaning_type);
                    let cm = builder.lam("_", two, |_| meaning_type);
                    let cz = builder.case_two(
                        cm,
                        builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                        builder.c0(ieee.ieee_neg_zero),
                        builder.var("neg"),
                    );
                    let ci = builder.case_two(
                        cm,
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.var("neg"),
                    );
                    let cf = builder.lam("a", pos_type, |builder| {
                        let cm = builder.lam("_", two, |_| meaning_type);
                        builder.case_two(
                            cm,
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_pos_ctor, builder.var("a")),
                            ),
                            builder.app1(
                                ieee.ieee_finite,
                                builder.app1(bin.bin_neg_ctor, builder.var("a")),
                            ),
                            builder.var("neg"),
                        )
                    });
                    builder.apps(nrec, &[mn, cz, ci, cf, builder.var("r")])
                })
            })
        },
    )?;

    let ieee_narrow_64_to_32 = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(ieee.ieee_meaning), builder.c0(ieee.ieee_meaning)),
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", meaning_type, |builder| {
                let mm = builder.lam("_", meaning_type, |_| meaning_type);
                let c_fin = builder.lam("q", bi, |builder| {
                    let mb = builder.lam("_", bi, |_| meaning_type);
                    builder.apps(
                        brec,
                        &[
                            mb,
                            builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                            builder.lam("a", pos_type, |builder| {
                                builder.app2(
                                    wrap_narrow_res,
                                    builder.two_zero(),
                                    builder.app1(narrow_mag, builder.var("a")),
                                )
                            }),
                            builder.lam("a", pos_type, |builder| {
                                builder.app2(
                                    wrap_narrow_res,
                                    builder.two_one(),
                                    builder.app1(narrow_mag, builder.var("a")),
                                )
                            }),
                            builder.var("q"),
                        ],
                    )
                });
                builder.apps(
                    irec,
                    &[
                        mm,
                        builder.c0(ieee.ieee_nan),
                        builder.c0(ieee.ieee_neg_inf),
                        builder.c0(ieee.ieee_pos_inf),
                        builder.c0(ieee.ieee_neg_zero),
                        c_fin,
                        builder.var("x"),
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

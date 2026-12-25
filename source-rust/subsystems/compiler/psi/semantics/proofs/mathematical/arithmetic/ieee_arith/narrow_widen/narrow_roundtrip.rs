// Proves `narrow_mag (widen_mag mag) = NFin mag` and lifts it to `ieee_narrow_widen_32`.

use super::bitlist_lemmas::BitlistLemmas;
use super::*;

pub(super) fn emit_narrow_roundtrip(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    ieee: IeeeOps,
    basic: IeeeBasicOps,
    bl: &BitlistLemmas,
) -> Option<IeeeNarrowWidenLaw> {
    let IeeeBasicOps {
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
        split_full,
        split_bits_rec,
        split_bits,
        prepend_bits,
        prepend_zeros,
        ieee_widen_32_to_64,
        ieee_narrow_64_to_32,
        strip_ty,
        strip_rec,
        sl_ty,
        sl_mk,
        sl_rec,
        narrow_ty,
        narrow_zero,
        narrow_inf,
        narrow_fin,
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
        ..
    } = basic;
    let BitlistLemmas {
        bitlist_len,
        bitlist_append,
        split_bits_prepend_exact,
        bitlist_zeros,
        count_add,
        split_bits_prepend_zeros_full,
        prepend_bits_zeros_append,
        split_bitlist_zeros,
        strip_msb_spec,
        count_lt,
        strip_len,
        split_bits_spec,
        pad_to_bits_len,
        bitlist_to_bin_pad,
        rem_info_zeros,
    } = *bl;
    let shl4 = |builder: &Builder<'_>, x: TermHandle| {
        builder.app1(
            bin.pos_x0,
            builder.app1(
                bin.pos_x0,
                builder.app1(bin.pos_x0, builder.app1(bin.pos_x0, x)),
            ),
        )
    };
    // (k) `narrow_widen_mag : Π(mag : BinPos). Id NarrowRes (narrow_mag (widen_mag mag)) (NFin mag)`
    //     Helper: `narrow_widen_sub_case` proves the subnormal case for each concrete `lm1 ∈ 0..=22`:
    //       Given `tail : BitList` with `bitlist_len tail = lm1`,
    //       `narrow_mag (widen_sub_dispatch lm1 tail) = NFin (prepend_bits tail POne)`!
    // Helper lemmas so `narrow_widen_sub` checks the generic proof once instead of 23 times.
    let bitlist_append_nil = push_def(
        arena,
        declarations,
        |builder| {
            let bl = builder.c0(bit_list);
            builder.pi("l", bl, |builder| {
                builder.id(
                    bl,
                    builder.app2(bitlist_append, builder.var("l"), builder.c0(bit_nil)),
                    builder.var("l"),
                )
            })
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let brec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("l_", bl, |builder| {
                    builder.id(
                        bl,
                        builder.app2(bitlist_append, builder.var("l_"), builder.c0(bit_nil)),
                        builder.var("l_"),
                    )
                });
                let cnil = builder.refl(bl, builder.c0(bit_nil));
                let step = |builder: &Builder<'_>, ctor: u32| {
                    builder.lam("t", bl, |builder| {
                        let ih_ty = builder.id(
                            bl,
                            builder.app2(bitlist_append, builder.var("t"), builder.c0(bit_nil)),
                            builder.var("t"),
                        );
                        builder.lam("ih", ih_ty, |builder| {
                            let tail_term = builder.var("t");
                            let step_fn = builder
                                .lam("_z", bl, |builder| builder.app1(ctor, builder.var("_z")));
                            builder.cong(
                                bl,
                                bl,
                                step_fn,
                                builder.app2(bitlist_append, tail_term, builder.c0(bit_nil)),
                                tail_term,
                                builder.var("ih"),
                            )
                        })
                    })
                };
                builder.apps(
                    brec,
                    &[
                        motive,
                        cnil,
                        step(builder, bit_0),
                        step(builder, bit_1),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    let count_add_zero_right = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            builder.pi("n", ct, |builder| {
                builder.id(
                    ct,
                    builder.app2(count_add, builder.var("n"), builder.c0(count_z)),
                    builder.var("n"),
                )
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let crec = builder.c_level(count_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.id(
                        ct,
                        builder.app2(count_add, builder.var("n_"), builder.c0(count_z)),
                        builder.var("n_"),
                    )
                });
                let cz = builder.refl(ct, builder.c0(count_z));
                let cs = builder.lam("k", ct, |builder| {
                    let ih_ty = builder.id(
                        ct,
                        builder.app2(count_add, builder.var("k"), builder.c0(count_z)),
                        builder.var("k"),
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let count_term = builder.var("k");
                        let step_fn = builder
                            .lam("_z", ct, |builder| builder.app1(count_s, builder.var("_z")));
                        builder.cong(
                            ct,
                            ct,
                            step_fn,
                            builder.app2(count_add, count_term, builder.c0(count_z)),
                            count_term,
                            builder.var("ih"),
                        )
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    #[rustfmt::skip]
    let narrow_sub_of_zeros = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            builder.pi("zpad", ct, |builder| {
                builder.pi("tail", bl, |builder| {
                    let zpad = builder.var("zpad");
                    let tail = builder.var("tail");
                    let frac = builder.app2(bitlist_append, builder.app1(bitlist_zeros, zpad), tail);
                    builder.id(
                        nr,
                        builder.app2(narrow_sub, zpad, frac),
                        builder.app1(narrow_fin, builder.app2(prepend_bits, tail, builder.c0(bin.pos_one))),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let nr = builder.c0(narrow_ty);
            let ri = builder.c0(rem_info_ty);
            let two = builder.two();
            let srec0 = builder.c_level(split_bits_rec, 0);
            let rrec0 = builder.c_level(ri_rec, 0);
            let prec0 = builder.c_level(bin.pos_rec, 0);
            builder.lam("zpad", ct, |builder| {
                builder.lam("tail", bl, |builder| {
                    let zpad = builder.var("zpad");
                    let tail = builder.var("tail");
                    let zeros = builder.app1(bitlist_zeros, zpad);
                    let frac = builder.app2(bitlist_append, zeros, tail);
                    let prefix_term = builder.app2(prepend_bits, tail, builder.c0(bin.pos_one));

                    // 1. prepend_bits frac POne = prepend_zeros zpad q
                    let e_sig = builder.apps(
                        builder.c0(prepend_bits_zeros_append),
                        &[zpad, tail, builder.c0(bin.pos_one)],
                    );
                    // 2. split_bits zpad (prepend_zeros zpad q) = SFull q (zeros ++ BNil)
                    let e_sp_add = builder.apps(
                        builder.c0(split_bits_prepend_zeros_full),
                        &[
                            zpad,
                            builder.c0(count_z),
                            prefix_term,
                            prefix_term,
                            builder.c0(bit_nil),
                            builder.refl(sb, builder.app2(split_full, prefix_term, builder.c0(bit_nil))),
                        ],
                    );
                    let e_sp_raw = builder.transport(
                        ct,
                        builder.lam("w", ct, |builder| {
                            builder.id(
                                sb,
                                builder.app2(
                                    split_bits,
                                    builder.var("w"),
                                    builder.app2(prepend_zeros, builder.var("zpad"), builder.shift(prefix_term, 0, 1)),
                                ),
                                builder.app2(
                                    split_full,
                                    builder.shift(prefix_term, 0, 1),
                                    builder.app2(bitlist_append, builder.shift(zeros, 0, 1), builder.c0(bit_nil)),
                                ),
                            )
                        }),
                        builder.app2(count_add, zpad, builder.c0(count_z)),
                        zpad,
                        builder.app1(count_add_zero_right, zpad),
                        e_sp_add,
                    );
                    // 3. SFull q (zeros ++ BNil) = SFull q zeros
                    let e_sp = builder.trans(
                        sb,
                        builder.app2(split_bits, zpad, builder.app2(prepend_zeros, zpad, prefix_term)),
                        builder.app2(split_full, prefix_term, builder.app2(bitlist_append, zeros, builder.c0(bit_nil))),
                        builder.app2(split_full, prefix_term, zeros),
                        e_sp_raw,
                        builder.cong(
                            bl,
                            sb,
                            builder.lam("_z", bl, |builder| {
                                builder.app2(split_full, builder.shift(prefix_term, 0, 1), builder.var("_z"))
                            }),
                            builder.app2(bitlist_append, zeros, builder.c0(bit_nil)),
                            zeros,
                            builder.app1(bitlist_append_nil, zeros),
                        ),
                    );
                    let e_sig_sp = builder.trans(
                        sb,
                        builder.app2(
                            split_bits,
                            zpad,
                            builder.app2(prepend_bits, frac, builder.c0(bin.pos_one)),
                        ),
                        builder.app2(split_bits, zpad, builder.app2(prepend_zeros, zpad, prefix_term)),
                        builder.app2(split_full, prefix_term, zeros),
                        builder.cong(
                            pos_type,
                            sb,
                            builder.lam("_z", pos_type, |builder| builder.app2(split_bits, builder.var("zpad"), builder.var("_z"))),
                            builder.app2(prepend_bits, frac, builder.c0(bin.pos_one)),
                            builder.app2(prepend_zeros, zpad, prefix_term),
                            e_sig,
                        ),
                        e_sp,
                    );
                    let f_ns = builder.lam("s", sb, |builder| {
                        let ms = builder.lam("_", sb, |_| nr);
                        builder.apps(
                            srec0,
                            &[
                                ms,
                                builder.lam("_q", pos_type, |builder| builder.c0(narrow_zero)),
                                builder.lam("qv", pos_type, |builder| {
                                    builder.lam("rem", bl, |builder| {
                                        builder.app1(
                                            narrow_fin,
                                            builder.app2(round_up_pos, builder.var("qv"), builder.var("rem")),
                                        )
                                    })
                                }),
                                builder.var("s"),
                            ],
                        )
                    });
                    // narrow_sub zpad frac = NFin (round_up_pos q zeros)
                    let s1 = builder.cong(
                        sb,
                        nr,
                        f_ns,
                        builder.app2(
                            split_bits,
                            zpad,
                            builder.app2(prepend_bits, frac, builder.c0(bin.pos_one)),
                        ),
                        builder.app2(split_full, prefix_term, zeros),
                        e_sig_sp,
                    );
                    // round_up_pos q zeros = q via rem_info_zeros zpad!
                    let f_ru = builder.lam("r_", ri, |builder| {
                        let mr = builder.lam("_", ri, |_| pos_type);
                        let br = builder.lam("h", two, |builder| {
                            builder.lam("s", two, |builder| {
                                let q3 = builder.shift(prefix_term, 0, 3);
                                let q_odd = builder.apps(
                                    prec0,
                                    &[
                                        builder.lam("_", pos_type, |_| two),
                                        builder.two_one(),
                                        builder.lam("_", pos_type, |builder| builder.lam("_", two, |builder| builder.two_zero())),
                                        builder.lam("_", pos_type, |builder| builder.lam("_", two, |builder| builder.two_one())),
                                        q3,
                                    ],
                                );
                                let up = two_and(builder, builder.var("h"), two_or(builder, builder.var("s"), q_odd));
                                let mp = builder.lam("_", two, |_| pos_type);
                                builder.case_two(mp, q3, builder.app1(arith.pos_succ, q3), up)
                            })
                        });
                        builder.app1(narrow_fin, builder.apps(rrec0, &[mr, br, builder.var("r_")]))
                    });
                    let s2 = builder.cong(
                        ri,
                        nr,
                        f_ru,
                        builder.app1(bitlist_rem_info, zeros),
                        builder.app2(ri_mk, builder.two_zero(), builder.two_zero()),
                        builder.app1(rem_info_zeros, zpad),
                    );
                    builder.trans(
                        nr,
                        builder.app2(narrow_sub, zpad, frac),
                        builder.app1(narrow_fin, builder.app2(round_up_pos, prefix_term, zeros)),
                        builder.app1(narrow_fin, prefix_term),
                        s1,
                        s2,
                    )
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let narrow_sub_roundtrip_case = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let nr = builder.c0(narrow_ty);
            let c52 = count_lit(builder, count_z, count_s, 52);
            builder.pi("zpad", ct, |builder| {
                builder.pi("k", ct, |builder| {
                    builder.pi("exp64", pos_type, |builder| {
                        builder.pi("tail", bl, |builder| {
                            let zpad = builder.var("zpad");
                            let count_term = builder.var("k");
                            let exp64 = builder.var("exp64");
                            let tail = builder.var("tail");
                            builder.arrow(
                                builder.id(ct, builder.app2(count_add, zpad, count_term), c52),
                                builder.arrow(
                                    builder.id(ct, builder.app1(bitlist_len, tail), count_term),
                                    builder.arrow(
                                        builder.pi("f", bl, |builder| {
                                            builder.id(
                                                nr,
                                                builder.app1(
                                                    narrow_after_52,
                                                    builder.app2(split_full, builder.var("exp64"), builder.var("f")),
                                                ),
                                                builder.app2(narrow_sub, builder.var("zpad"), builder.var("f")),
                                            )
                                        }),
                                        builder.id(
                                            nr,
                                            builder.app1(
                                                narrow_mag,
                                                builder.app2(
                                                    prepend_zeros,
                                                    zpad,
                                                    builder.app2(prepend_bits, tail, exp64),
                                                ),
                                            ),
                                            builder.app1(
                                                narrow_fin,
                                                builder.app2(prepend_bits, tail, builder.c0(bin.pos_one)),
                                            ),
                                        ),
                                    ),
                                ),
                            )
                        })
                    })
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let nr = builder.c0(narrow_ty);
            let c52 = count_lit(builder, count_z, count_s, 52);
            builder.lam("zpad", ct, |builder| {
                builder.lam("k", ct, |builder| {
                    builder.lam("exp64", pos_type, |builder| {
                        builder.lam("tail", bl, |builder| {
                            let zpad = builder.var("zpad");
                            let count_term = builder.var("k");
                            builder.lam("hsum", builder.id(ct, builder.app2(count_add, zpad, count_term), c52), |builder| {
                                let count_term = builder.var("k");
                                let tail = builder.var("tail");
                                builder.lam("hlen", builder.id(ct, builder.app1(bitlist_len, tail), count_term), |builder| {
                                    builder.lam(
                                        "hdisp",
                                        builder.pi("f", bl, |builder| {
                                            builder.id(
                                                nr,
                                                builder.app1(
                                                    narrow_after_52,
                                                    builder.app2(split_full, builder.var("exp64"), builder.var("f")),
                                                ),
                                                builder.app2(narrow_sub, builder.var("zpad"), builder.var("f")),
                                            )
                                        }),
                                        |builder| {
                                            let zpad = builder.var("zpad");
                                            let count_term = builder.var("k");
                                            let exp64 = builder.var("exp64");
                                            let tail = builder.var("tail");
                                            let pe = builder.app2(prepend_bits, tail, exp64);
                                            let widened = builder.app2(prepend_zeros, zpad, pe);
                                            let frac = builder.app2(
                                                bitlist_append,
                                                builder.app1(bitlist_zeros, zpad),
                                                tail,
                                            );
                                            let prefix_term = builder.app2(prepend_bits, tail, builder.c0(bin.pos_one));
                                            let e_exact =
                                                builder.app2(split_bits_prepend_exact, tail, exp64);
                                            let e_k = builder.transport(
                                                ct,
                                                builder.lam("w", ct, |builder| {
                                                    builder.id(
                                                        sb,
                                                        builder.app2(
                                                            split_bits,
                                                            builder.var("w"),
                                                            builder.shift(pe, 0, 1),
                                                        ),
                                                        builder.app2(
                                                            split_full,
                                                            builder.var("exp64"),
                                                            builder.var("tail"),
                                                        ),
                                                    )
                                                }),
                                                builder.app1(bitlist_len, tail),
                                                count_term,
                                                builder.var("hlen"),
                                                e_exact,
                                            );
                                            let e_add = builder.apps(
                                                builder.c0(split_bits_prepend_zeros_full),
                                                &[zpad, count_term, pe, exp64, tail, e_k],
                                            );
                                            let e_52 = builder.transport(
                                                ct,
                                                builder.lam("w", ct, |builder| {
                                                    builder.id(
                                                        sb,
                                                        builder.app2(
                                                            split_bits,
                                                            builder.var("w"),
                                                            builder.shift(widened, 0, 1),
                                                        ),
                                                        builder.app2(
                                                            split_full,
                                                            builder.var("exp64"),
                                                            builder.shift(frac, 0, 1),
                                                        ),
                                                    )
                                                }),
                                                builder.app2(count_add, zpad, count_term),
                                                c52,
                                                builder.var("hsum"),
                                                e_add,
                                            );
                                            let s1 = builder.cong(
                                                sb,
                                                nr,
                                                builder.c0(narrow_after_52),
                                                builder.app2(split_bits, c52, widened),
                                                builder.app2(split_full, exp64, frac),
                                                e_52,
                                            );
                                            let s12 = builder.trans(
                                                nr,
                                                builder.app1(narrow_mag, widened),
                                                builder.app1(
                                                    narrow_after_52,
                                                    builder.app2(split_full, exp64, frac),
                                                ),
                                                builder.app2(narrow_sub, zpad, frac),
                                                s1,
                                                builder.apps(builder.var("hdisp"), &[frac]),
                                            );
                                            builder.trans(
                                                nr,
                                                builder.app1(narrow_mag, widened),
                                                builder.app2(narrow_sub, zpad, frac),
                                                builder.app1(narrow_fin, prefix_term),
                                                s12,
                                                builder.app2(narrow_sub_of_zeros, zpad, tail),
                                            )
                                        },
                                    )
                                })
                            })
                        })
                    })
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let narrow_widen_sub = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            let two = builder.two();
            let c23 = count_lit(builder, count_z, count_s, 23);
            builder.pi("lm1", ct, |builder| {
                builder.pi("tail", bl, |builder| {
                    let lm1 = builder.var("lm1");
                    let tail = builder.var("tail");
                    builder.arrow(
                        builder.id(two, builder.app2(count_lt, lm1, c23), builder.two_one()),
                        builder.arrow(
                            builder.id(ct, builder.app1(bitlist_len, tail), lm1),
                            builder.id(
                                nr,
                                builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, lm1, tail)),
                                builder.app1(narrow_fin, builder.app2(prepend_bits, tail, builder.c0(bin.pos_one))),
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let nr = builder.c0(narrow_ty);
            let two = builder.two();
            let crec = builder.c_level(count_rec, 0);
            let c23 = count_lit(builder, count_z, count_s, 23);
            let c52 = count_lit(builder, count_z, count_s, 52);

            let two_disc_local = |builder: &Builder<'_>, goal: TermHandle, eq: TermHandle| {
                let zero_bit = builder.two_zero();
                let one_bit = builder.two_one();
                let motive = builder.lam("_nd_w", two, |builder| {
                    let witness_term = builder.var("_nd_w");
                    builder.lam("_nd_p", builder.id(two, zero_bit, witness_term), |builder| {
                        let witness_term = builder.var("_nd_w");
                        let goal2 = builder.shift(goal, 0, 2);
                        let dm = builder.lam("_nd_b", two, |builder| builder.type_n(0));
                        builder.case_two(dm, builder.id(two, zero_bit, zero_bit), goal2, witness_term)
                    })
                });
                builder.id_elim(motive, builder.refl(two, zero_bit), one_bit, eq)
            };

            let goal_for = |builder: &Builder<'_>, lm1: TermHandle| {
                builder.pi("tail", bl, |builder| {
                    let lm1 = builder.shift(lm1, 0, 1);
                    let tail = builder.var("tail");
                    builder.arrow(
                        builder.id(two, builder.app2(count_lt, lm1, c23), builder.two_one()),
                        builder.arrow(
                            builder.id(ct, builder.app1(bitlist_len, tail), lm1),
                            builder.id(
                                nr,
                                builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, lm1, tail)),
                                builder.app1(narrow_fin, builder.app2(prepend_bits, tail, builder.c0(bin.pos_one))),
                            ),
                        ),
                    )
                })
            };

            // For a concrete k ∈ 0..=22:
            //   exp64 = 874 + k (concrete!), zpad = 52 - k (concrete!), count_add zpad k = 52 (Refl!)
            let prove_concrete = |builder: &Builder<'_>, count_term: u32| {
                let k_c = count_lit(builder, count_z, count_s, count_term);
                let zpad = count_lit(builder, count_z, count_s, 52 - count_term);
                let exp64 = pos_lit(builder, bin, 874 + u128::from(count_term));
                builder.lam("tail", bl, |builder| {
                    builder.lam("_hlt", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                        let tail = builder.var("tail");
                        builder.lam("hlen", builder.id(ct, builder.app1(bitlist_len, tail), k_c), |builder| {
                            let tail = builder.var("tail");
                            builder.apps(
                                builder.c0(narrow_sub_roundtrip_case),
                                &[
                                    zpad,
                                    k_c,
                                    exp64,
                                    tail,
                                    builder.refl(ct, c52),
                                    builder.var("hlen"),
                                    builder.lam("f", bl, |builder| {
                                        builder.refl(nr, builder.app2(narrow_sub, zpad, builder.var("f")))
                                    }),
                                ],
                            )
                        })
                    })
                })
            };

            fn build_sub_proof(
                builder: &Builder<'_>,
                ct: TermHandle,
                bl: TermHandle,
                nr: TermHandle,
                two: TermHandle,
                crec: TermHandle,
                c23: TermHandle,
                count_z: u32,
                count_s: u32,
                count_lt: u32,
                bitlist_len: u32,
                narrow_mag: u32,
                widen_sub_dispatch: u32,
                narrow_fin: u32,
                prepend_bits: u32,
                pos_one: u32,
                remaining_count: u32,
                scrut: TermHandle,
                prove_concrete: &impl Fn(&Builder<'_>, u32) -> TermHandle,
                two_disc_local: &impl Fn(&Builder<'_>, TermHandle, TermHandle) -> TermHandle,
            ) -> TermHandle {
                if remaining_count == 23 {
                    // lm1 = 23 + rest: count_lt (23 + rest) 23 reduces to `count_lt rest CZ` = Zero!
                    let lm1_term = {
                        let mut current_term = scrut;
                        for _ in 0..23 {
                            current_term = builder.app1(count_s, current_term);
                        }
                        current_term
                    };
                    return builder.lam("tail", bl, |builder| {
                        let lm1_1 = builder.shift(lm1_term, 0, 1);
                        let scrut1 = builder.shift(scrut, 0, 1);
                        builder.lam(
                            "hlt",
                            builder.id(two, builder.app2(count_lt, scrut1, builder.c0(count_z)), builder.two_one()),
                            |builder| {
                                let tail = builder.var("tail");
                                let lm1_2 = builder.shift(lm1_1, 0, 1);
                                let scrut2 = builder.shift(scrut1, 0, 1);
                                builder.lam("_hlen", builder.id(ct, builder.app1(bitlist_len, tail), lm1_2), |builder| {
                                    let tail = builder.var("tail");
                                    let lm1_3 = builder.shift(lm1_2, 0, 1);
                                    let scrut3 = builder.shift(scrut2, 0, 1);
                                    let goal = builder.id(
                                        nr,
                                        builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, lm1_3, tail)),
                                        builder.app1(
                                            narrow_fin,
                                            builder.app2(prepend_bits, tail, builder.c0(pos_one)),
                                        ),
                                    );
                                    // Case split on scrut3: both CZ and CS _ reduce `count_lt scrut3 CZ` to Zero!
                                    let ms = builder.lam("s_", ct, |builder| {
                                        builder.arrow(
                                            builder.id(
                                                two,
                                                builder.app2(count_lt, builder.var("s_"), builder.c0(count_z)),
                                                builder.two_one(),
                                            ),
                                            builder.shift(goal, 0, 1),
                                        )
                                    });
                                    let bz =
                                        builder.lam("h0", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                            two_disc_local(builder, builder.shift(goal, 0, 1), builder.var("h0"))
                                        });
                                    let bs = builder.lam("j", ct, |builder| {
                                        let ih_ty = builder.arrow(
                                            builder.id(
                                                two,
                                                builder.app2(count_lt, builder.var("j"), builder.c0(count_z)),
                                                builder.two_one(),
                                            ),
                                            builder.shift(goal, 0, 1),
                                        );
                                        builder.lam("_ih", ih_ty, |builder| {
                                            builder.lam("h0", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                                two_disc_local(builder, builder.shift(goal, 0, 3), builder.var("h0"))
                                            })
                                        })
                                    });
                                    builder.apps(builder.apps(crec, &[ms, bz, bs, scrut3]), &[builder.var("hlt")])
                                })
                            },
                        )
                    });
                }
                let mc = builder.lam("r_", ct, |builder| {
                    let mut lm1 = builder.var("r_");
                    for _ in 0..remaining_count {
                        lm1 = builder.app1(count_s, lm1);
                    }
                    builder.pi("tail", bl, |builder| {
                        let lm1 = builder.shift(lm1, 0, 1);
                        let tail = builder.var("tail");
                        builder.arrow(
                            builder.id(two, builder.app2(count_lt, lm1, c23), builder.two_one()),
                            builder.arrow(
                                builder.id(ct, builder.app1(bitlist_len, tail), lm1),
                                builder.id(
                                    nr,
                                    builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, lm1, tail)),
                                    builder.app1(narrow_fin, builder.app2(prepend_bits, tail, builder.c0(pos_one))),
                                ),
                            ),
                        )
                    })
                });
                let cz = prove_concrete(builder, remaining_count);
                let cs = builder.lam("rest", ct, |builder| {
                    let ih_ty = {
                        let mut lm1 = builder.var("rest");
                        for _ in 0..remaining_count {
                            lm1 = builder.app1(count_s, lm1);
                        }
                        builder.pi("tail", bl, |builder| {
                            let lm1 = builder.shift(lm1, 0, 1);
                            let tail = builder.var("tail");
                            builder.arrow(
                                builder.id(two, builder.app2(count_lt, lm1, c23), builder.two_one()),
                                builder.arrow(
                                    builder.id(ct, builder.app1(bitlist_len, tail), lm1),
                                    builder.id(
                                        nr,
                                        builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, lm1, tail)),
                                        builder.app1(
                                            narrow_fin,
                                            builder.app2(prepend_bits, tail, builder.c0(pos_one)),
                                        ),
                                    ),
                                ),
                            )
                        })
                    };
                    builder.lam("_ih", ih_ty, |builder| {
                        build_sub_proof(
                            builder,
                            ct,
                            bl,
                            nr,
                            two,
                            crec,
                            c23,
                            count_z,
                            count_s,
                            count_lt,
                            bitlist_len,
                            narrow_mag,
                            widen_sub_dispatch,
                            narrow_fin,
                            prepend_bits,
                            pos_one,
                            remaining_count + 1,
                            builder.var("rest"),
                            prove_concrete,
                            two_disc_local,
                        )
                    })
                });
                builder.apps(crec, &[mc, cz, cs, scrut])
            }

            let _ = goal_for;
            builder.lam("lm1", ct, |builder| {
                build_sub_proof(
                    builder,
                    ct,
                    bl,
                    nr,
                    two,
                    crec,
                    c23,
                    count_z,
                    count_s,
                    count_lt,
                    bitlist_len,
                    narrow_mag,
                    widen_sub_dispatch,
                    narrow_fin,
                    prepend_bits,
                    bin.pos_one,
                    0,
                    builder.var("lm1"),
                    &prove_concrete,
                    &two_disc_local,
                )
            })
        },
    )?;

    // (l) `narrow_widen_mag : Π(mag : BinPos). Id NarrowRes (narrow_mag (widen_mag mag)) (NFin mag)`
    let narrow_52_to_7_lemma = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let nr = builder.c0(narrow_ty);
            let c23 = count_lit(builder, count_z, count_s, 23);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let c7 = count_lit(builder, count_z, count_s, 7);
            let zeros29 = builder.app1(bitlist_zeros, c29);
            builder.pi("exp64", pos_type, |builder| {
                builder.pi("frac23", bl, |builder| {
                    let exp64 = builder.var("exp64");
                    let frac23 = builder.var("frac23");
                    let word_term = builder.app2(
                        prepend_zeros,
                        c29,
                        builder.app2(prepend_bits, frac23, exp64),
                    );
                    let f64 = builder.app2(bitlist_append, zeros29, frac23);
                    builder.arrow(
                        builder.id(ct, builder.app1(bitlist_len, frac23), c23),
                        builder.id(
                            nr,
                            builder.app1(narrow_mag, word_term),
                            builder.apps(
                                builder.c0(narrow_after_7),
                                &[exp64, f64, builder.app2(split_bits, c7, exp64)],
                            ),
                        ),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let nr = builder.c0(narrow_ty);
            let c23 = count_lit(builder, count_z, count_s, 23);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let c52 = count_lit(builder, count_z, count_s, 52);
            let zeros29 = builder.app1(bitlist_zeros, c29);
            builder.lam("exp64", pos_type, |builder| {
                builder.lam("frac23", bl, |builder| {
                    let frac23 = builder.var("frac23");
                    builder.lam(
                        "h23",
                        builder.id(ct, builder.app1(bitlist_len, frac23), c23),
                        |builder| {
                            let exp64 = builder.var("exp64");
                            let frac23 = builder.var("frac23");
                            let pe = builder.app2(prepend_bits, frac23, exp64);
                            let word_term = builder.app2(prepend_zeros, c29, pe);
                            let f64 = builder.app2(bitlist_append, zeros29, frac23);
                            let e_ex = builder.app2(split_bits_prepend_exact, frac23, exp64);
                            let e_23 = builder.transport(
                                ct,
                                builder.lam("w", ct, |builder| {
                                    builder.id(
                                        sb,
                                        builder.app2(
                                            split_bits,
                                            builder.var("w"),
                                            builder.shift(pe, 0, 1),
                                        ),
                                        builder.app2(
                                            split_full,
                                            builder.var("exp64"),
                                            builder.var("frac23"),
                                        ),
                                    )
                                }),
                                builder.app1(bitlist_len, frac23),
                                c23,
                                builder.var("h23"),
                                e_ex,
                            );
                            let e_52 = builder.apps(
                                builder.c0(split_bits_prepend_zeros_full),
                                &[c29, c23, pe, exp64, frac23, e_23],
                            );
                            builder.cong(
                                sb,
                                nr,
                                builder.c0(narrow_after_52),
                                builder.app2(split_bits, c52, word_term),
                                builder.app2(split_full, exp64, f64),
                                e_52,
                            )
                        },
                    )
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let narrow_norm_zeros_lemma = push_def(
        arena,
        declarations,
        |builder| {
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let nr = builder.c0(narrow_ty);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let zeros29 = builder.app1(bitlist_zeros, c29);
            builder.pi("exp32", pos_type, |builder| {
                builder.pi("frac23", bl, |builder| {
                    let exp32 = builder.var("exp32");
                    let frac23 = builder.var("frac23");
                    let f64 = builder.app2(bitlist_append, zeros29, frac23);
                    builder.id(
                        nr,
                        builder.app2(narrow_norm, exp32, f64),
                        builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, exp32)),
                    )
                })
            })
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sl = builder.c0(sl_ty);
            let nr = builder.c0(narrow_ty);
            let ri = builder.c0(rem_info_ty);
            let two = builder.two();
            let slrec0 = builder.c_level(sl_rec, 0);
            let rrec0 = builder.c_level(ri_rec, 0);
            let prec0 = builder.c_level(bin.pos_rec, 0);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let zeros29 = builder.app1(bitlist_zeros, c29);
            let inf32_mag = pos_lit(builder, bin, 0x7f80_0000);
            builder.lam("exp32", pos_type, |builder| {
                builder.lam("frac23", bl, |builder| {
                    let exp32 = builder.var("exp32");
                    let frac23 = builder.var("frac23");
                    let f64 = builder.app2(bitlist_append, zeros29, frac23);
                    let e_sl = builder.app2(split_bitlist_zeros, c29, frac23);
                    let f_nn = builder.lam("s", sl, |builder| {
                        let msl = builder.lam("_", sl, |_| nr);
                        let br = builder.lam("rem29", bl, |builder| {
                            builder.lam("hi23", bl, |builder| {
                                let mr = builder.lam("_", ri, |_| nr);
                                let rbr = builder.lam("h", two, |builder| {
                                    builder.lam("s_", two, |builder| {
                                        let mag32 =
                                            builder.app2(prepend_bits, builder.var("hi23"), builder.var("exp32"));
                                        let q_odd = builder.apps(
                                            prec0,
                                            &[
                                                builder.lam("_", pos_type, |_| two),
                                                builder.two_one(),
                                                builder.lam("_", pos_type, |builder| {
                                                    builder.lam("_", two, |builder| builder.two_zero())
                                                }),
                                                builder.lam("_", pos_type, |builder| builder.lam("_", two, |builder| builder.two_one())),
                                                mag32,
                                            ],
                                        );
                                        let up =
                                            two_and(builder, builder.var("h"), two_or(builder, builder.var("s_"), q_odd));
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
                                builder.apps(rrec0, &[mr, rbr, builder.app1(bitlist_rem_info, builder.var("rem29"))])
                            })
                        });
                        builder.apps(slrec0, &[msl, br, builder.var("s")])
                    });
                    let s1 = builder.cong(
                        sl,
                        nr,
                        f_nn,
                        builder.app2(split_bitlist, c29, f64),
                        builder.app2(sl_mk, zeros29, frac23),
                        e_sl,
                    );
                    let f_ri = builder.lam("r_", ri, |builder| {
                        let mr = builder.lam("_", ri, |_| nr);
                        let rbr = builder.lam("h", two, |builder| {
                            builder.lam("s_", two, |builder| {
                                let mag32 = builder.app2(prepend_bits, builder.var("frac23"), builder.var("exp32"));
                                let q_odd = builder.apps(
                                    prec0,
                                    &[
                                        builder.lam("_", pos_type, |_| two),
                                        builder.two_one(),
                                        builder.lam("_", pos_type, |builder| builder.lam("_", two, |builder| builder.two_zero())),
                                        builder.lam("_", pos_type, |builder| builder.lam("_", two, |builder| builder.two_one())),
                                        mag32,
                                    ],
                                );
                                let up = two_and(builder, builder.var("h"), two_or(builder, builder.var("s_"), q_odd));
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
                        builder.apps(rrec0, &[mr, rbr, builder.var("r_")])
                    });
                    let mid = builder.apps(f_ri, &[builder.app1(bitlist_rem_info, zeros29)]);
                    let s2 = builder.cong(
                        ri,
                        nr,
                        f_ri,
                        builder.app1(bitlist_rem_info, zeros29),
                        builder.app2(ri_mk, builder.two_zero(), builder.two_zero()),
                        builder.app1(rem_info_zeros, c29),
                    );
                    builder.trans(
                        nr,
                        builder.app2(narrow_norm, exp32, f64),
                        mid,
                        builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, exp32)),
                        s1,
                        s2,
                    )
                })
            })
        },
    )?;

    #[rustfmt::skip]
    let narrow_widen_mag = push_def(
        arena,
        declarations,
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let nr = builder.c0(narrow_ty);
            builder.pi("mag", pos_type, |builder| {
                let mag = builder.var("mag");
                builder.id(
                    nr,
                    builder.app1(narrow_mag, builder.app1(widen_mag, mag)),
                    builder.app1(narrow_fin, mag),
                )
            })
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let sb = builder.c0(split_bits_ty);
            let st = builder.c0(strip_ty);
            let sl = builder.c0(sl_ty);
            let nr = builder.c0(narrow_ty);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            let srec0 = builder.c_level(split_bits_rec, 0);
            let srec1 = builder.c_level(split_bits_rec, 1);
            let strec0 = builder.c_level(strip_rec, 0);
            let strec1 = builder.c_level(strip_rec, 1);
            let slrec0 = builder.c_level(sl_rec, 0);
            let prec0 = builder.c_level(bin.pos_rec, 0);
            let brec0 = builder.c_level(bin.bin_int_rec, 0);
            let c23 = count_lit(builder, count_z, count_s, 23);
            let c29 = count_lit(builder, count_z, count_s, 29);
            let c7 = count_lit(builder, count_z, count_s, 7);
            let p7 = pos_lit(builder, bin, 7);
            let p8 = pos_lit(builder, bin, 8);
            let zeros29 = builder.app1(bitlist_zeros, c29);

            let step_52_to_7 =
                |builder: &Builder<'_>, exp64: TermHandle, frac23: TermHandle, h23: TermHandle| {
                    builder.apps(builder.c0(narrow_52_to_7_lemma), &[exp64, frac23, h23])
                };

            let step_narrow_norm = |builder: &Builder<'_>, exp32: TermHandle, frac23: TermHandle| {
                builder.app2(narrow_norm_zeros_lemma, exp32, frac23)
            };

            let spec_23 = |builder: &Builder<'_>, mag: TermHandle, s: TermHandle| {
                let ms = builder.lam("_", sb, |builder| builder.type_n(0));
                let br_s = builder.lam("q", pos_type, |builder| {
                    let quotient_term = builder.var("q");
                    builder.sigma("_1", builder.id(pos_type, quotient_term, builder.shift(mag, 0, 1)), |builder| {
                        builder.id(
                            two,
                            builder.app2(count_lt, builder.app1(strip_len, builder.shift(quotient_term, 0, 1)), c23),
                            builder.two_one(),
                        )
                    })
                });
                let br_f = builder.lam("hi", pos_type, |builder| {
                    builder.lam("lo", bl, |builder| {
                        let high_term = builder.var("hi");
                        let low_term = builder.var("lo");
                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, low_term), c23), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(low_term, 0, 1), builder.shift(high_term, 0, 1)),
                                builder.shift(mag, 0, 3),
                            )
                        })
                    })
                });
                builder.apps(srec1, &[ms, br_s, br_f, s])
            };

            let spec_7 = |builder: &Builder<'_>, exp32: TermHandle, s: TermHandle| {
                let ms = builder.lam("_", sb, |builder| builder.type_n(0));
                let br_s = builder.lam("q", pos_type, |builder| {
                    let quotient_term = builder.var("q");
                    builder.sigma("_1", builder.id(pos_type, quotient_term, builder.shift(exp32, 0, 1)), |builder| {
                        builder.id(
                            two,
                            builder.app2(count_lt, builder.app1(strip_len, builder.shift(quotient_term, 0, 1)), c7),
                            builder.two_one(),
                        )
                    })
                });
                let br_f = builder.lam("hi", pos_type, |builder| {
                    builder.lam("lo", bl, |builder| {
                        let high_term = builder.var("hi");
                        let low_term = builder.var("lo");
                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, low_term), c7), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(low_term, 0, 1), builder.shift(high_term, 0, 1)),
                                builder.shift(exp32, 0, 3),
                            )
                        })
                    })
                });
                builder.apps(srec1, &[ms, br_s, br_f, s])
            };

            builder.lam("mag", pos_type, |builder| {
                let mag = builder.var("mag");
                // Eliminate `split_bits 23 mag` carrying its spec!
                let ms23 = builder.lam("s23", sb, |builder| {
                    let mag1 = builder.shift(mag, 0, 1);
                    let s23 = builder.var("s23");
                    let w_s23 = {
                        // Body of widen_mag applied to s23
                        let ms = builder.lam("_", sb, |_| pos_type);
                        let br_s = builder.lam("q", pos_type, |builder| {
                            let mst = builder.lam("_", st, |_| pos_type);
                            let br = builder.lam("tail", bl, |builder| {
                                builder.lam("lm1", ct, |builder| {
                                    builder.app2(widen_sub_dispatch, builder.var("lm1"), builder.var("tail"))
                                })
                            });
                            builder.apps(strec0, &[mst, br, builder.app1(strip_msb, builder.var("q"))])
                        });
                        let br_f = builder.lam("exp32", pos_type, |builder| {
                            builder.lam("frac23", bl, |builder| {
                                let ms7 = builder.lam("_", sb, |_| pos_type);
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
                                let e_full = builder.lam("hi_e", pos_type, |builder| {
                                    builder.lam("low7", bl, |builder| {
                                        let mp = builder.lam("_", pos_type, |_| pos_type);
                                        let h1 = {
                                            let cm = builder.lam("_", two, |_| pos_type);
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
                                        let h_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                            builder.lam("r", pos_type, |builder| {
                                                builder.lam("_ih", pos_type, |builder| {
                                                    let exp64 = builder.app2(
                                                        prepend_bits,
                                                        builder.var("low7"),
                                                        shl4(builder, builder.app1(ctor, builder.var("r"))),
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
                                            prec0,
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
                                    srec0,
                                    &[ms7, e_small, e_full, builder.app2(split_bits, c7, builder.var("exp32"))],
                                )
                            })
                        });
                        builder.apps(srec0, &[ms, br_s, br_f, s23])
                    };
                    builder.arrow(
                        spec_23(builder, mag1, s23),
                        builder.id(nr, builder.app1(narrow_mag, w_s23), builder.app1(narrow_fin, mag1)),
                    )
                });

                // Branch 1: Subnormal `SSmall q`
                let br23_s = builder.lam("q", pos_type, |builder| {
                    let quotient_term = builder.var("q");
                    let mag = builder.var("mag");
                    let h_ty = builder.sigma("_1", builder.id(pos_type, quotient_term, mag), |builder| {
                        builder.id(
                            two,
                            builder.app2(count_lt, builder.app1(strip_len, builder.shift(quotient_term, 0, 1)), c23),
                            builder.two_one(),
                        )
                    });
                    builder.lam("h23", h_ty, |builder| {
                        let quotient_term = builder.var("q");
                        let h23 = builder.var("h23");
                        // Eliminate `strip_msb q` carrying `strip_msb_spec q`!
                        let mst = builder.lam("st_", st, |builder| {
                            let quotient_term = builder.var("q");
                            let mag = builder.var("mag");
                            let st_ = builder.var("st_");
                            let w_st = builder.apps(
                                strec0,
                                &[
                                    builder.lam("_", st, |_| pos_type),
                                    builder.lam("t", bl, |builder| {
                                        builder.lam("c", ct, |builder| {
                                            builder.app2(widen_sub_dispatch, builder.var("c"), builder.var("t"))
                                        })
                                    }),
                                    st_,
                                ],
                            );
                            let sl_st = builder.apps(
                                strec0,
                                &[
                                    builder.lam("_", st, |_| ct),
                                    builder.lam("_t", bl, |builder| builder.lam("c", ct, |builder| builder.var("c"))),
                                    st_,
                                ],
                            );
                            let sp_st = builder.apps(
                                strec1,
                                &[
                                    builder.lam("_", st, |builder| builder.type_n(0)),
                                    builder.lam("t", bl, |builder| {
                                        builder.lam("c", ct, |builder| {
                                            let current_term = builder.var("t");
                                            let count_term = builder.var("c");
                                            let q2 = builder.shift(quotient_term, 0, 2);
                                            builder.sigma(
                                                "_1",
                                                builder.id(ct, builder.app1(bitlist_len, current_term), count_term),
                                                |builder| {
                                                    builder.id(
                                                        pos_type,
                                                        builder.app2(
                                                            prepend_bits,
                                                            builder.shift(current_term, 0, 1),
                                                            builder.c0(bin.pos_one),
                                                        ),
                                                        builder.shift(q2, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    }),
                                    st_,
                                ],
                            );
                            builder.arrow(
                                builder.id(two, builder.app2(count_lt, sl_st, c23), builder.two_one()),
                                builder.arrow(
                                    sp_st,
                                    builder.id(nr, builder.app1(narrow_mag, w_st), builder.app1(narrow_fin, mag)),
                                ),
                            )
                        });
                        let br_st = builder.lam("t", bl, |builder| {
                            builder.lam("c", ct, |builder| {
                                let current_term = builder.var("t");
                                let count_term = builder.var("c");
                                let quotient_term = builder.var("q");
                                let hlt_ty = builder.id(two, builder.app2(count_lt, count_term, c23), builder.two_one());
                                let hsp_ty =
                                    builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, current_term), count_term), |builder| {
                                        builder.id(
                                            pos_type,
                                            builder.app2(
                                                prepend_bits,
                                                builder.shift(current_term, 0, 1),
                                                builder.c0(bin.pos_one),
                                            ),
                                            builder.shift(quotient_term, 0, 1),
                                        )
                                    });
                                builder.lam("hlt", hlt_ty, |builder| {
                                    builder.lam("hsp", builder.shift(hsp_ty, 0, 1), |builder| {
                                        let current_term = builder.var("t");
                                        let count_term = builder.var("c");
                                        let quotient_term = builder.var("q");
                                        let mag = builder.var("mag");
                                        let hsp = builder.var("hsp");
                                        let s1 = builder.apps(
                                            builder.c0(narrow_widen_sub),
                                            &[count_term, current_term, builder.var("hlt"), builder.fst(hsp)],
                                        );
                                        let pt1 = builder.app2(prepend_bits, current_term, builder.c0(bin.pos_one));
                                        let step_fn = builder.lam("_z", pos_type, |builder| builder.app1(narrow_fin, builder.var("_z")));
                                        let s2 = builder.cong(pos_type, nr, step_fn, pt1, quotient_term, builder.snd(hsp));
                                        let s3 = builder.cong(pos_type, nr, step_fn, quotient_term, mag, builder.fst(builder.var("h23")));
                                        builder.trans_chain(
                                            nr,
                                            builder.app1(narrow_mag, builder.app2(widen_sub_dispatch, count_term, current_term)),
                                            &[
                                                (builder.app1(narrow_fin, pt1), s1),
                                                (builder.app1(narrow_fin, quotient_term), s2),
                                                (builder.app1(narrow_fin, mag), s3),
                                            ],
                                        )
                                    })
                                })
                            })
                        });
                        builder.apps(
                            builder.apps(strec0, &[mst, br_st, builder.app1(strip_msb, quotient_term)]),
                            &[builder.snd(h23), builder.app1(strip_msb_spec, quotient_term)],
                        )
                    })
                });

                // Branch 2: `SFull exp32 frac23`
                let build_ms7 = |builder: &Builder<'_>| {
                    builder.lam("s7", sb, |builder| {
                        let exp32 = builder.var("exp32");
                        let mag = builder.var("mag");
                        let s7 = builder.var("s7");
                        let motive = builder.lam("_", sb, |_| pos_type);
                        let e_s = builder.lam("e7", pos_type, |builder| {
                            let exp64 =
                                builder.app2(prepend_bits, builder.app2(pad_to_bits, c7, builder.var("e7")), p7);
                            builder.app2(
                                prepend_zeros,
                                c29,
                                builder.app2(prepend_bits, builder.var("frac23"), exp64),
                            )
                        });
                        let e_f = bind_lams(builder, &[("hi_e", pos_type), ("low7", bl)], |builder| {
                            let mp = builder.lam("_", pos_type, |_| pos_type);
                            let cm = builder.lam("_", two, |_| pos_type);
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
                                    builder.app2(prepend_bits, builder.var("low7"), shl4(builder, builder.c0(bin.pos_one))),
                                ),
                            );
                            let h1 =
                                builder.case_two(cm, norm, junk, builder.app1(bitlist_all_one, builder.var("low7")));
                            let h_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                bind_lams(builder, &[("r", pos_type), ("_ih", pos_type)], |builder| {
                                    let exp64 = builder.app2(
                                        prepend_bits,
                                        builder.var("low7"),
                                        shl4(builder, builder.app1(ctor, builder.var("r"))),
                                    );
                                    builder.app2(
                                        prepend_zeros,
                                        c29,
                                        builder.app2(prepend_bits, builder.var("frac23"), exp64),
                                    )
                                })
                            };
                            builder.apps(
                                prec0,
                                &[
                                    mp,
                                    h1,
                                    h_gt1(builder, bin.pos_x0),
                                    h_gt1(builder, bin.pos_x1),
                                    builder.var("hi_e"),
                                ],
                            )
                        });
                        let w_s7 = builder.apps(srec0, &[motive, e_s, e_f, s7]);
                        builder.arrow(
                            spec_7(builder, exp32, s7),
                            builder.id(nr, builder.app1(narrow_mag, w_s7), builder.app1(narrow_fin, mag)),
                        )
                    })
                };

                let build_br7_s = |builder: &Builder<'_>| {
                    builder.lam("e7", pos_type, |builder| {
                        let e7 = builder.var("e7");
                        let exp32 = builder.var("exp32");
                        let h7_ty = builder.sigma("_1", builder.id(pos_type, e7, exp32), |builder| {
                            builder.id(
                                two,
                                builder.app2(count_lt, builder.app1(strip_len, builder.shift(e7, 0, 1)), c7),
                                builder.two_one(),
                            )
                        });
                        builder.lam("h7", h7_ty, |builder| {
                            let e7 = builder.var("e7");
                            let exp32 = builder.var("exp32");
                            let frac23 = builder.var("frac23");
                            let mag = builder.var("mag");
                            let h23 = builder.var("h23");
                            let h7 = builder.var("h7");
                            let pad7 = builder.app2(pad_to_bits, c7, e7);
                            let exp64 = builder.app2(prepend_bits, pad7, p7);
                            let f64 = builder.app2(bitlist_append, zeros29, frac23);
                            let word_term = builder.app2(prepend_zeros, c29, builder.app2(prepend_bits, frac23, exp64));

                            let s1 = step_52_to_7(builder, exp64, frac23, builder.fst(h23));
                            let e_sp7_ex = builder.app2(split_bits_prepend_exact, pad7, p7);
                            let e_sp7 = builder.transport(
                                ct,
                                builder.lam("w_", ct, |builder| {
                                    builder.id(
                                        sb,
                                        builder.app2(split_bits, builder.var("w_"), builder.shift(exp64, 0, 1)),
                                        builder.app2(split_full, p7, builder.shift(pad7, 0, 1)),
                                    )
                                }),
                                builder.app1(bitlist_len, pad7),
                                c7,
                                builder.app2(pad_to_bits_len, c7, e7),
                                e_sp7_ex,
                            );
                            let s2 = builder.cong(
                                sb,
                                nr,
                                builder.lam("s", sb, |builder| {
                                    builder.apps(
                                        builder.c0(narrow_after_7),
                                        &[builder.shift(exp64, 0, 1), builder.shift(f64, 0, 1), builder.var("s")],
                                    )
                                }),
                                builder.app2(split_bits, c7, exp64),
                                builder.app2(split_full, p7, pad7),
                                e_sp7,
                            );
                            let e_b2b = builder.apps(builder.c0(bitlist_to_bin_pad), &[c7, e7, builder.snd(h7)]);
                            let f_br7 = builder.lam("z", bi, |builder| {
                                let f64_1 = builder.shift(f64, 0, 1);
                                let mb = builder.lam("_", bi, |_| nr);
                                let c30 = count_lit(builder, count_z, count_s, 30);
                                builder.apps(
                                    brec0,
                                    &[
                                        mb,
                                        builder.app2(narrow_sub, c30, f64_1),
                                        builder.lam("e_", pos_type, |builder| {
                                            builder.app2(narrow_norm, builder.var("e_"), builder.shift(f64_1, 0, 1))
                                        }),
                                        builder.lam("_", pos_type, |builder| builder.c0(narrow_zero)),
                                        builder.var("z"),
                                    ],
                                )
                            });
                            let s3 = builder.cong(
                                bi,
                                nr,
                                f_br7,
                                builder.app1(bitlist_to_bin, pad7),
                                builder.app1(bin.bin_pos_ctor, e7),
                                e_b2b,
                            );
                            let s4 = step_narrow_norm(builder, e7, frac23);
                            let s5 = builder.cong(
                                pos_type,
                                nr,
                                builder.lam("e_", pos_type, |builder| {
                                    builder.app1(
                                        narrow_fin,
                                        builder.app2(prepend_bits, builder.shift(frac23, 0, 1), builder.var("e_")),
                                    )
                                }),
                                e7,
                                exp32,
                                builder.fst(h7),
                            );
                            let s6 = builder.cong(
                                pos_type,
                                nr,
                                builder.c0(narrow_fin),
                                builder.app2(prepend_bits, frac23, exp32),
                                mag,
                                builder.snd(h23),
                            );
                            builder.trans_chain(
                                nr,
                                builder.app1(narrow_mag, word_term),
                                &[
                                    (
                                        builder.apps(
                                            builder.c0(narrow_after_7),
                                            &[exp64, f64, builder.app2(split_bits, c7, exp64)],
                                        ),
                                        s1,
                                    ),
                                    (
                                        builder.apps(
                                            builder.c0(narrow_after_7),
                                            &[exp64, f64, builder.app2(split_full, p7, pad7)],
                                        ),
                                        s2,
                                    ),
                                    (builder.app2(narrow_norm, e7, f64), s3),
                                    (builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, e7)), s4),
                                    (builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, exp32)), s5),
                                    (builder.app1(narrow_fin, mag), s6),
                                ],
                            )
                        })
                    })
                };

                let prove_junk = |builder: &Builder<'_>, top: TermHandle, h_eq_exp32: TermHandle| {
                    let low7 = builder.var("low7");
                    let frac23 = builder.var("frac23");
                    let exp32 = builder.var("exp32");
                    let mag = builder.var("mag");
                    let h23 = builder.var("h23");
                    let h7 = builder.var("h7");
                    let hi64 = shl4(builder, top);
                    let exp64 = builder.app2(prepend_bits, low7, hi64);
                    let f64 = builder.app2(bitlist_append, zeros29, frac23);
                    let word_term = builder.app2(prepend_zeros, c29, builder.app2(prepend_bits, frac23, exp64));
                    let s1 = step_52_to_7(builder, exp64, frac23, builder.fst(h23));
                    let e_sp7_ex = builder.app2(split_bits_prepend_exact, low7, hi64);
                    let e_sp7 = builder.transport(
                        ct,
                        builder.lam("w_", ct, |builder| {
                            builder.id(
                                sb,
                                builder.app2(split_bits, builder.var("w_"), builder.shift(exp64, 0, 1)),
                                builder.app2(split_full, builder.shift(hi64, 0, 1), builder.shift(low7, 0, 1)),
                            )
                        }),
                        builder.app1(bitlist_len, low7),
                        c7,
                        builder.fst(h7),
                        e_sp7_ex,
                    );
                    let s2 = builder.cong(
                        sb,
                        nr,
                        builder.lam("s", sb, |builder| {
                            builder.apps(
                                builder.c0(narrow_after_7),
                                &[builder.shift(exp64, 0, 1), builder.shift(f64, 0, 1), builder.var("s")],
                            )
                        }),
                        builder.app2(split_bits, c7, exp64),
                        builder.app2(split_full, hi64, low7),
                        e_sp7,
                    );
                    let e_sl = builder.app2(split_bitlist_zeros, c29, frac23);
                    let f_j = builder.lam("s", sl, |builder| {
                        let low7_1 = builder.shift(low7, 0, 1);
                        let top_1 = builder.shift(top, 0, 1);
                        let msl = builder.lam("_", sl, |_| nr);
                        let br = bind_lams(builder, &[("_r", bl), ("hi23", bl)], |builder| {
                            let e32 =
                                builder.app2(prepend_bits, builder.shift(low7_1, 0, 2), builder.shift(top_1, 0, 2));
                            builder.app1(narrow_fin, builder.app2(prepend_bits, builder.var("hi23"), e32))
                        });
                        builder.apps(slrec0, &[msl, br, builder.var("s")])
                    });
                    let s3 = builder.cong(
                        sl,
                        nr,
                        f_j,
                        builder.app2(split_bitlist, c29, f64),
                        builder.app2(sl_mk, zeros29, frac23),
                        e_sl,
                    );
                    let e_built = builder.app2(prepend_bits, low7, top);
                    let s4 = builder.cong(
                        pos_type,
                        nr,
                        builder.lam("e_", pos_type, |builder| {
                            builder.app1(
                                narrow_fin,
                                builder.app2(prepend_bits, builder.shift(frac23, 0, 1), builder.var("e_")),
                            )
                        }),
                        e_built,
                        exp32,
                        h_eq_exp32,
                    );
                    let s5 = builder.cong(
                        pos_type,
                        nr,
                        builder.c0(narrow_fin),
                        builder.app2(prepend_bits, frac23, exp32),
                        mag,
                        builder.snd(h23),
                    );
                    builder.trans_chain(
                        nr,
                        builder.app1(narrow_mag, word_term),
                        &[
                            (
                                builder.apps(
                                    builder.c0(narrow_after_7),
                                    &[exp64, f64, builder.app2(split_bits, c7, exp64)],
                                ),
                                s1,
                            ),
                            (
                                builder.apps(
                                    builder.c0(narrow_after_7),
                                    &[exp64, f64, builder.app2(split_full, hi64, low7)],
                                ),
                                s2,
                            ),
                            (
                                builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, e_built)),
                                s3,
                            ),
                            (builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, exp32)), s4),
                            (builder.app1(narrow_fin, mag), s5),
                        ],
                    )
                };

                let build_br_one_br0 = |builder: &Builder<'_>, ao: TermHandle| {
                    builder.lam("hao", builder.id(two, ao, builder.two_zero()), |builder| {
                        let low7 = builder.var("low7");
                        let frac23 = builder.var("frac23");
                        let exp32 = builder.var("exp32");
                        let mag = builder.var("mag");
                        let h23 = builder.var("h23");
                        let h7 = builder.var("h7");
                        let exp64 = builder.app2(prepend_bits, low7, p8);
                        let f64 = builder.app2(bitlist_append, zeros29, frac23);
                        let word_term = builder.app2(prepend_zeros, c29, builder.app2(prepend_bits, frac23, exp64));
                        let s1 = step_52_to_7(builder, exp64, frac23, builder.fst(h23));
                        let e_sp7_ex = builder.app2(split_bits_prepend_exact, low7, p8);
                        let e_sp7 = builder.transport(
                            ct,
                            builder.lam("w_", ct, |builder| {
                                builder.id(
                                    sb,
                                    builder.app2(split_bits, builder.var("w_"), builder.shift(exp64, 0, 1)),
                                    builder.app2(split_full, p8, builder.shift(low7, 0, 1)),
                                )
                            }),
                            builder.app1(bitlist_len, low7),
                            c7,
                            builder.fst(h7),
                            e_sp7_ex,
                        );
                        let s2 = builder.cong(
                            sb,
                            nr,
                            builder.lam("s", sb, |builder| {
                                builder.apps(
                                    builder.c0(narrow_after_7),
                                    &[builder.shift(exp64, 0, 1), builder.shift(f64, 0, 1), builder.var("s")],
                                )
                            }),
                            builder.app2(split_bits, c7, exp64),
                            builder.app2(split_full, p8, low7),
                            e_sp7,
                        );
                        let e_built = builder.app2(prepend_bits, low7, builder.c0(bin.pos_one));
                        let f_b8 = builder.lam("b_", two, |builder| {
                            builder.case_two(
                                builder.lam("_", two, |_| nr),
                                builder.app2(narrow_norm, builder.shift(e_built, 0, 1), builder.shift(f64, 0, 1)),
                                builder.c0(narrow_inf),
                                builder.var("b_"),
                            )
                        });
                        let s3 = builder.cong(
                            two,
                            nr,
                            f_b8,
                            builder.app1(bitlist_all_one, low7),
                            builder.two_zero(),
                            builder.var("hao"),
                        );
                        let s4 = step_narrow_norm(builder, e_built, frac23);
                        let s5 = builder.cong(
                            pos_type,
                            nr,
                            builder.lam("e_", pos_type, |builder| {
                                builder.app1(
                                    narrow_fin,
                                    builder.app2(prepend_bits, builder.shift(frac23, 0, 1), builder.var("e_")),
                                )
                            }),
                            e_built,
                            exp32,
                            builder.var("heq"),
                        );
                        let s6 = builder.cong(
                            pos_type,
                            nr,
                            builder.c0(narrow_fin),
                            builder.app2(prepend_bits, frac23, exp32),
                            mag,
                            builder.snd(h23),
                        );
                        builder.trans_chain(
                            nr,
                            builder.app1(narrow_mag, word_term),
                            &[
                                (
                                    builder.apps(
                                        builder.c0(narrow_after_7),
                                        &[exp64, f64, builder.app2(split_bits, c7, exp64)],
                                    ),
                                    s1,
                                ),
                                (
                                    builder.apps(
                                        builder.c0(narrow_after_7),
                                        &[exp64, f64, builder.app2(split_full, p8, low7)],
                                    ),
                                    s2,
                                ),
                                (builder.app2(narrow_norm, e_built, f64), s3),
                                (
                                    builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, e_built)),
                                    s4,
                                ),
                                (builder.app1(narrow_fin, builder.app2(prepend_bits, frac23, exp32)), s5),
                                (builder.app1(narrow_fin, mag), s6),
                            ],
                        )
                    })
                };

                let build_br7_f = |builder: &Builder<'_>| {
                    bind_lams(builder, &[("hi_e", pos_type), ("low7", bl)], |builder| {
                        let hi_e = builder.var("hi_e");
                        let low7 = builder.var("low7");
                        let exp32 = builder.var("exp32");
                        let h7_ty = builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, low7), c7), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(low7, 0, 1), builder.shift(hi_e, 0, 1)),
                                builder.shift(exp32, 0, 1),
                            )
                        });
                        builder.lam("h7", h7_ty, |builder| {
                            let m_hi = builder.lam("hi_", pos_type, |builder| {
                                let hi_ = builder.var("hi_");
                                let low7 = builder.var("low7");
                                let frac23 = builder.var("frac23");
                                let exp32 = builder.var("exp32");
                                let mag = builder.var("mag");
                                let mp = builder.lam("_", pos_type, |_| pos_type);
                                let cm = builder.lam("_", two, |_| pos_type);
                                let norm = builder.app2(
                                    prepend_zeros,
                                    c29,
                                    builder.app2(prepend_bits, frac23, builder.app2(prepend_bits, low7, p8)),
                                );
                                let junk = builder.app2(
                                    prepend_zeros,
                                    c29,
                                    builder.app2(
                                        prepend_bits,
                                        frac23,
                                        builder.app2(prepend_bits, low7, shl4(builder, builder.c0(bin.pos_one))),
                                    ),
                                );
                                let h1 = builder.case_two(cm, norm, junk, builder.app1(bitlist_all_one, low7));
                                let h_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                    bind_lams(builder, &[("r", pos_type), ("_ih", pos_type)], |builder| {
                                        let exp64 = builder.app2(
                                            prepend_bits,
                                            builder.var("low7"),
                                            shl4(builder, builder.app1(ctor, builder.var("r"))),
                                        );
                                        builder.app2(
                                            prepend_zeros,
                                            c29,
                                            builder.app2(prepend_bits, builder.var("frac23"), exp64),
                                        )
                                    })
                                };
                                let w_hi = builder.apps(
                                    prec0,
                                    &[mp, h1, h_gt1(builder, bin.pos_x0), h_gt1(builder, bin.pos_x1), hi_],
                                );
                                builder.arrow(
                                    builder.id(pos_type, builder.app2(prepend_bits, low7, hi_), exp32),
                                    builder.id(nr, builder.app1(narrow_mag, w_hi), builder.app1(narrow_fin, mag)),
                                )
                            });
                            let heq_one_ty = builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.var("low7"), builder.c0(bin.pos_one)),
                                builder.var("exp32"),
                            );
                            let br_one = builder.lam("heq", heq_one_ty, |builder| {
                                let low7 = builder.var("low7");
                                let frac23 = builder.var("frac23");
                                let mag = builder.var("mag");
                                let ao = builder.app1(bitlist_all_one, low7);
                                let norm_w = builder.app2(
                                    prepend_zeros,
                                    c29,
                                    builder.app2(prepend_bits, frac23, builder.app2(prepend_bits, low7, p8)),
                                );
                                let junk_w = builder.app2(
                                    prepend_zeros,
                                    c29,
                                    builder.app2(
                                        prepend_bits,
                                        frac23,
                                        builder.app2(prepend_bits, low7, shl4(builder, builder.c0(bin.pos_one))),
                                    ),
                                );
                                let cm = builder.lam("b_", two, |builder| {
                                    let b_ = builder.var("b_");
                                    let w_b = builder.case_two(
                                        builder.lam("_", two, |_| pos_type),
                                        builder.shift(norm_w, 0, 1),
                                        builder.shift(junk_w, 0, 1),
                                        b_,
                                    );
                                    builder.arrow(
                                        builder.id(two, builder.shift(ao, 0, 1), b_),
                                        builder.id(
                                            nr,
                                            builder.app1(narrow_mag, w_b),
                                            builder.app1(narrow_fin, builder.shift(mag, 0, 1)),
                                        ),
                                    )
                                });
                                let br0 = build_br_one_br0(builder, ao);
                                let br1 = builder.lam("_hao", builder.id(two, ao, builder.two_one()), |builder| {
                                    prove_junk(builder, builder.c0(bin.pos_one), builder.var("heq"))
                                });
                                builder.apps(builder.case_two(cm, br0, br1, ao), &[builder.refl(two, ao)])
                            });
                            let br_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                builder.lam("r", pos_type, |builder| {
                                    let ih_ty = builder.apps(builder.shift(m_hi, 0, 1), &[builder.var("r")]);
                                    builder.lam("_ih", ih_ty, |builder| {
                                        let top = builder.app1(ctor, builder.var("r"));
                                        let eq_ty = builder.id(
                                            pos_type,
                                            builder.app2(prepend_bits, builder.var("low7"), top),
                                            builder.var("exp32"),
                                        );
                                        builder.lam("heq", eq_ty, |builder| {
                                            prove_junk(builder, builder.app1(ctor, builder.var("r")), builder.var("heq"))
                                        })
                                    })
                                })
                            };
                            builder.apps(
                                builder.apps(
                                    prec0,
                                    &[
                                        m_hi,
                                        br_one,
                                        br_gt1(builder, bin.pos_x0),
                                        br_gt1(builder, bin.pos_x1),
                                        builder.var("hi_e"),
                                    ],
                                ),
                                &[builder.snd(builder.var("h7"))],
                            )
                        })
                    })
                };

                let br23_f = bind_lams(builder, &[("exp32", pos_type), ("frac23", bl)], |builder| {
                    let exp32 = builder.var("exp32");
                    let frac23 = builder.var("frac23");
                    let mag = builder.var("mag");
                    let h_ty = builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, frac23), c23), |builder| {
                        builder.id(
                            pos_type,
                            builder.app2(prepend_bits, builder.shift(frac23, 0, 1), builder.shift(exp32, 0, 1)),
                            builder.shift(mag, 0, 1),
                        )
                    });
                    builder.lam("h23", h_ty, |builder| {
                        let exp32 = builder.var("exp32");
                        let ms7 = build_ms7(builder);
                        let br7_s = build_br7_s(builder);
                        let br7_f = build_br7_f(builder);
                        builder.apps(
                            builder.apps(srec0, &[ms7, br7_s, br7_f, builder.app2(split_bits, c7, exp32)]),
                            &[builder.app2(split_bits_spec, c7, exp32)],
                        )
                    })
                });

                builder.apps(
                    builder.apps(srec0, &[ms23, br23_s, br23_f, builder.app2(split_bits, c23, mag)]),
                    &[builder.app2(split_bits_spec, c23, mag)],
                )
            })
        },
    )?;

    // (m) `ieee_narrow_widen_32 : Π(x : IeeeMeaning). Id IeeeMeaning (ieee_narrow_64_to_32 (ieee_widen_32_to_64 x)) x`
    let ieee_narrow_widen_32 = push_def(
        arena,
        declarations,
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            builder.pi("x", meaning_type, |builder| {
                let value_term = builder.var("x");
                builder.id(
                    meaning_type,
                    builder.app1(
                        ieee_narrow_64_to_32,
                        builder.app1(ieee_widen_32_to_64, value_term),
                    ),
                    value_term,
                )
            })
        },
        |builder| {
            let meaning_type = builder.c0(ieee.ieee_meaning);
            let bi = builder.c0(bin.bin_int);
            let pos_type = builder.c0(bin.bin_pos);
            let nr = builder.c0(narrow_ty);
            let irec = builder.c_level(ieee.ieee_meaning_rec, 0);
            let brec = builder.c_level(bin.bin_int_rec, 0);
            builder.lam("x", meaning_type, |builder| {
                let mm = builder.lam("x_", meaning_type, |builder| {
                    let value_term = builder.var("x_");
                    builder.id(
                        meaning_type,
                        builder.app1(
                            ieee_narrow_64_to_32,
                            builder.app1(ieee_widen_32_to_64, value_term),
                        ),
                        value_term,
                    )
                });
                let c_fin = builder.lam("q", bi, |builder| {
                    let mb = builder.lam("q_", bi, |builder| {
                        let value_term = builder.app1(ieee.ieee_finite, builder.var("q_"));
                        builder.id(
                            meaning_type,
                            builder.app1(
                                ieee_narrow_64_to_32,
                                builder.app1(ieee_widen_32_to_64, value_term),
                            ),
                            value_term,
                        )
                    });
                    let cz = builder.refl(
                        meaning_type,
                        builder.app1(ieee.ieee_finite, builder.c0(bin.bin_zero)),
                    );
                    let cp = builder.lam("a", pos_type, |builder| {
                        let arg_term = builder.var("a");
                        let step_fn = builder.lam("r", nr, |builder| {
                            builder.app2(wrap_narrow_res, builder.two_zero(), builder.var("r"))
                        });
                        builder.cong(
                            nr,
                            meaning_type,
                            step_fn,
                            builder.app1(narrow_mag, builder.app1(widen_mag, arg_term)),
                            builder.app1(narrow_fin, arg_term),
                            builder.app1(narrow_widen_mag, arg_term),
                        )
                    });
                    let cn = builder.lam("a", pos_type, |builder| {
                        let arg_term = builder.var("a");
                        let step_fn = builder.lam("r", nr, |builder| {
                            builder.app2(wrap_narrow_res, builder.two_one(), builder.var("r"))
                        });
                        builder.cong(
                            nr,
                            meaning_type,
                            step_fn,
                            builder.app1(narrow_mag, builder.app1(widen_mag, arg_term)),
                            builder.app1(narrow_fin, arg_term),
                            builder.app1(narrow_widen_mag, arg_term),
                        )
                    });
                    builder.apps(brec, &[mb, cz, cp, cn, builder.var("q")])
                });
                builder.apps(
                    irec,
                    &[
                        mm,
                        builder.refl(meaning_type, builder.c0(ieee.ieee_nan)),
                        builder.refl(meaning_type, builder.c0(ieee.ieee_neg_inf)),
                        builder.refl(meaning_type, builder.c0(ieee.ieee_pos_inf)),
                        builder.refl(meaning_type, builder.c0(ieee.ieee_neg_zero)),
                        c_fin,
                        builder.var("x"),
                    ],
                )
            })
        },
    )?;

    Some(IeeeNarrowWidenLaw {
        ieee_narrow_widen_32,
    })
}

use super::bitlist_lemmas::BitlistLemmas;
use super::*;

#[allow(clippy::too_many_arguments, unused_variables)]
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
        split_small,
        split_full,
        split_bits_rec,
        split_bits,
        prepend_bits,
        prepend_zeros,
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
        bitlist_to_bin_zeros,
        zeros_len,
        pad_to_bits_len,
        bitlist_to_bin_pad,
        rem_info_zeros,
    } = *bl;
    let shl4 = |b: &Builder<'_>, x: TermHandle| {
        b.app1(
            bin.pos_x0,
            b.app1(bin.pos_x0, b.app1(bin.pos_x0, b.app1(bin.pos_x0, x))),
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
        |b| {
            let bl = b.c0(bit_list);
            b.pi("l", bl, |b| {
                b.id(
                    bl,
                    b.app2(bitlist_append, b.var("l"), b.c0(bit_nil)),
                    b.var("l"),
                )
            })
        },
        |b| {
            let bl = b.c0(bit_list);
            let brec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("l_", bl, |b| {
                    b.id(
                        bl,
                        b.app2(bitlist_append, b.var("l_"), b.c0(bit_nil)),
                        b.var("l_"),
                    )
                });
                let cnil = b.refl(bl, b.c0(bit_nil));
                let step = |b: &Builder<'_>, ctor: u32| {
                    b.lam("t", bl, |b| {
                        let ih_ty = b.id(
                            bl,
                            b.app2(bitlist_append, b.var("t"), b.c0(bit_nil)),
                            b.var("t"),
                        );
                        b.lam("ih", ih_ty, |b| {
                            let t = b.var("t");
                            let f = b.lam("_z", bl, |b| b.app1(ctor, b.var("_z")));
                            b.cong(
                                bl,
                                bl,
                                f,
                                b.app2(bitlist_append, t, b.c0(bit_nil)),
                                t,
                                b.var("ih"),
                            )
                        })
                    })
                };
                b.apps(brec, &[m, cnil, step(b, bit_0), step(b, bit_1), b.var("l")])
            })
        },
    )?;

    let count_add_zero_right = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            b.pi("n", ct, |b| {
                b.id(ct, b.app2(count_add, b.var("n"), b.c0(count_z)), b.var("n"))
            })
        },
        |b| {
            let ct = b.c0(count);
            let crec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.id(
                        ct,
                        b.app2(count_add, b.var("n_"), b.c0(count_z)),
                        b.var("n_"),
                    )
                });
                let cz = b.refl(ct, b.c0(count_z));
                let cs = b.lam("k", ct, |b| {
                    let ih_ty = b.id(ct, b.app2(count_add, b.var("k"), b.c0(count_z)), b.var("k"));
                    b.lam("ih", ih_ty, |b| {
                        let k = b.var("k");
                        let f = b.lam("_z", ct, |b| b.app1(count_s, b.var("_z")));
                        b.cong(
                            ct,
                            ct,
                            f,
                            b.app2(count_add, k, b.c0(count_z)),
                            k,
                            b.var("ih"),
                        )
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    let narrow_sub_of_zeros = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            b.pi("zpad", ct, |b| {
                b.pi("tail", bl, |b| {
                    let zpad = b.var("zpad");
                    let tail = b.var("tail");
                    let frac = b.app2(bitlist_append, b.app1(bitlist_zeros, zpad), tail);
                    b.id(
                        nr,
                        b.app2(narrow_sub, zpad, frac),
                        b.app1(narrow_fin, b.app2(prepend_bits, tail, b.c0(bin.pos_one))),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let nr = b.c0(narrow_ty);
            let ri = b.c0(rem_info_ty);
            let two = b.two();
            let srec0 = b.c_level(split_bits_rec, 0);
            let rrec0 = b.c_level(ri_rec, 0);
            let prec0 = b.c_level(bin.pos_rec, 0);
            b.lam("zpad", ct, |b| {
                b.lam("tail", bl, |b| {
                    let zpad = b.var("zpad");
                    let tail = b.var("tail");
                    let zeros = b.app1(bitlist_zeros, zpad);
                    let frac = b.app2(bitlist_append, zeros, tail);
                    let q = b.app2(prepend_bits, tail, b.c0(bin.pos_one));

                    // 1. prepend_bits frac POne = prepend_zeros zpad q
                    let e_sig = b.apps(
                        b.c0(prepend_bits_zeros_append),
                        &[zpad, tail, b.c0(bin.pos_one)],
                    );
                    // 2. split_bits zpad (prepend_zeros zpad q) = SFull q (zeros ++ BNil)
                    let e_sp_add = b.apps(
                        b.c0(split_bits_prepend_zeros_full),
                        &[
                            zpad,
                            b.c0(count_z),
                            q,
                            q,
                            b.c0(bit_nil),
                            b.refl(sb, b.app2(split_full, q, b.c0(bit_nil))),
                        ],
                    );
                    let e_sp_raw = b.transport(
                        ct,
                        b.lam("w", ct, |b| {
                            b.id(
                                sb,
                                b.app2(
                                    split_bits,
                                    b.var("w"),
                                    b.app2(prepend_zeros, b.var("zpad"), b.shift(q, 0, 1)),
                                ),
                                b.app2(
                                    split_full,
                                    b.shift(q, 0, 1),
                                    b.app2(bitlist_append, b.shift(zeros, 0, 1), b.c0(bit_nil)),
                                ),
                            )
                        }),
                        b.app2(count_add, zpad, b.c0(count_z)),
                        zpad,
                        b.app1(count_add_zero_right, zpad),
                        e_sp_add,
                    );
                    // 3. SFull q (zeros ++ BNil) = SFull q zeros
                    let e_sp = b.trans(
                        sb,
                        b.app2(split_bits, zpad, b.app2(prepend_zeros, zpad, q)),
                        b.app2(split_full, q, b.app2(bitlist_append, zeros, b.c0(bit_nil))),
                        b.app2(split_full, q, zeros),
                        e_sp_raw,
                        b.cong(
                            bl,
                            sb,
                            b.lam("_z", bl, |b| {
                                b.app2(split_full, b.shift(q, 0, 1), b.var("_z"))
                            }),
                            b.app2(bitlist_append, zeros, b.c0(bit_nil)),
                            zeros,
                            b.app1(bitlist_append_nil, zeros),
                        ),
                    );
                    let e_sig_sp = b.trans(
                        sb,
                        b.app2(
                            split_bits,
                            zpad,
                            b.app2(prepend_bits, frac, b.c0(bin.pos_one)),
                        ),
                        b.app2(split_bits, zpad, b.app2(prepend_zeros, zpad, q)),
                        b.app2(split_full, q, zeros),
                        b.cong(
                            p,
                            sb,
                            b.lam("_z", p, |b| b.app2(split_bits, b.var("zpad"), b.var("_z"))),
                            b.app2(prepend_bits, frac, b.c0(bin.pos_one)),
                            b.app2(prepend_zeros, zpad, q),
                            e_sig,
                        ),
                        e_sp,
                    );
                    let f_ns = b.lam("s", sb, |b| {
                        let ms = b.lam("_", sb, |_| nr);
                        b.apps(
                            srec0,
                            &[
                                ms,
                                b.lam("_q", p, |b| b.c0(narrow_zero)),
                                b.lam("qv", p, |b| {
                                    b.lam("rem", bl, |b| {
                                        b.app1(
                                            narrow_fin,
                                            b.app2(round_up_pos, b.var("qv"), b.var("rem")),
                                        )
                                    })
                                }),
                                b.var("s"),
                            ],
                        )
                    });
                    // narrow_sub zpad frac = NFin (round_up_pos q zeros)
                    let s1 = b.cong(
                        sb,
                        nr,
                        f_ns,
                        b.app2(
                            split_bits,
                            zpad,
                            b.app2(prepend_bits, frac, b.c0(bin.pos_one)),
                        ),
                        b.app2(split_full, q, zeros),
                        e_sig_sp,
                    );
                    // round_up_pos q zeros = q via rem_info_zeros zpad!
                    let f_ru = b.lam("r_", ri, |b| {
                        let mr = b.lam("_", ri, |_| p);
                        let br = b.lam("h", two, |b| {
                            b.lam("s", two, |b| {
                                let q3 = b.shift(q, 0, 3);
                                let q_odd = b.apps(
                                    prec0,
                                    &[
                                        b.lam("_", p, |_| two),
                                        b.two_one(),
                                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                                        q3,
                                    ],
                                );
                                let up = two_and(b, b.var("h"), two_or(b, b.var("s"), q_odd));
                                let mp = b.lam("_", two, |_| p);
                                b.case_two(mp, q3, b.app1(arith.pos_succ, q3), up)
                            })
                        });
                        b.app1(narrow_fin, b.apps(rrec0, &[mr, br, b.var("r_")]))
                    });
                    let s2 = b.cong(
                        ri,
                        nr,
                        f_ru,
                        b.app1(bitlist_rem_info, zeros),
                        b.app2(ri_mk, b.two_zero(), b.two_zero()),
                        b.app1(rem_info_zeros, zpad),
                    );
                    b.trans(
                        nr,
                        b.app2(narrow_sub, zpad, frac),
                        b.app1(narrow_fin, b.app2(round_up_pos, q, zeros)),
                        b.app1(narrow_fin, q),
                        s1,
                        s2,
                    )
                })
            })
        },
    )?;

    let narrow_sub_roundtrip_case = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let nr = b.c0(narrow_ty);
            let c52 = count_lit(b, count_z, count_s, 52);
            b.pi("zpad", ct, |b| {
                b.pi("k", ct, |b| {
                    b.pi("exp64", p, |b| {
                        b.pi("tail", bl, |b| {
                            let zpad = b.var("zpad");
                            let k = b.var("k");
                            let exp64 = b.var("exp64");
                            let tail = b.var("tail");
                            b.arrow(
                                b.id(ct, b.app2(count_add, zpad, k), c52),
                                b.arrow(
                                    b.id(ct, b.app1(bitlist_len, tail), k),
                                    b.arrow(
                                        b.pi("f", bl, |b| {
                                            b.id(
                                                nr,
                                                b.app1(
                                                    narrow_after_52,
                                                    b.app2(split_full, b.var("exp64"), b.var("f")),
                                                ),
                                                b.app2(narrow_sub, b.var("zpad"), b.var("f")),
                                            )
                                        }),
                                        b.id(
                                            nr,
                                            b.app1(
                                                narrow_mag,
                                                b.app2(
                                                    prepend_zeros,
                                                    zpad,
                                                    b.app2(prepend_bits, tail, exp64),
                                                ),
                                            ),
                                            b.app1(
                                                narrow_fin,
                                                b.app2(prepend_bits, tail, b.c0(bin.pos_one)),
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
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let nr = b.c0(narrow_ty);
            let c52 = count_lit(b, count_z, count_s, 52);
            b.lam("zpad", ct, |b| {
                b.lam("k", ct, |b| {
                    b.lam("exp64", p, |b| {
                        b.lam("tail", bl, |b| {
                            let zpad = b.var("zpad");
                            let k = b.var("k");
                            b.lam("hsum", b.id(ct, b.app2(count_add, zpad, k), c52), |b| {
                                let k = b.var("k");
                                let tail = b.var("tail");
                                b.lam("hlen", b.id(ct, b.app1(bitlist_len, tail), k), |b| {
                                    b.lam(
                                        "hdisp",
                                        b.pi("f", bl, |b| {
                                            b.id(
                                                nr,
                                                b.app1(
                                                    narrow_after_52,
                                                    b.app2(split_full, b.var("exp64"), b.var("f")),
                                                ),
                                                b.app2(narrow_sub, b.var("zpad"), b.var("f")),
                                            )
                                        }),
                                        |b| {
                                            let zpad = b.var("zpad");
                                            let k = b.var("k");
                                            let exp64 = b.var("exp64");
                                            let tail = b.var("tail");
                                            let pe = b.app2(prepend_bits, tail, exp64);
                                            let widened = b.app2(prepend_zeros, zpad, pe);
                                            let frac = b.app2(
                                                bitlist_append,
                                                b.app1(bitlist_zeros, zpad),
                                                tail,
                                            );
                                            let q = b.app2(prepend_bits, tail, b.c0(bin.pos_one));
                                            let e_exact =
                                                b.app2(split_bits_prepend_exact, tail, exp64);
                                            let e_k = b.transport(
                                                ct,
                                                b.lam("w", ct, |b| {
                                                    b.id(
                                                        sb,
                                                        b.app2(
                                                            split_bits,
                                                            b.var("w"),
                                                            b.shift(pe, 0, 1),
                                                        ),
                                                        b.app2(
                                                            split_full,
                                                            b.var("exp64"),
                                                            b.var("tail"),
                                                        ),
                                                    )
                                                }),
                                                b.app1(bitlist_len, tail),
                                                k,
                                                b.var("hlen"),
                                                e_exact,
                                            );
                                            let e_add = b.apps(
                                                b.c0(split_bits_prepend_zeros_full),
                                                &[zpad, k, pe, exp64, tail, e_k],
                                            );
                                            let e_52 = b.transport(
                                                ct,
                                                b.lam("w", ct, |b| {
                                                    b.id(
                                                        sb,
                                                        b.app2(
                                                            split_bits,
                                                            b.var("w"),
                                                            b.shift(widened, 0, 1),
                                                        ),
                                                        b.app2(
                                                            split_full,
                                                            b.var("exp64"),
                                                            b.shift(frac, 0, 1),
                                                        ),
                                                    )
                                                }),
                                                b.app2(count_add, zpad, k),
                                                c52,
                                                b.var("hsum"),
                                                e_add,
                                            );
                                            let s1 = b.cong(
                                                sb,
                                                nr,
                                                b.c0(narrow_after_52),
                                                b.app2(split_bits, c52, widened),
                                                b.app2(split_full, exp64, frac),
                                                e_52,
                                            );
                                            let s12 = b.trans(
                                                nr,
                                                b.app1(narrow_mag, widened),
                                                b.app1(
                                                    narrow_after_52,
                                                    b.app2(split_full, exp64, frac),
                                                ),
                                                b.app2(narrow_sub, zpad, frac),
                                                s1,
                                                b.apps(b.var("hdisp"), &[frac]),
                                            );
                                            b.trans(
                                                nr,
                                                b.app1(narrow_mag, widened),
                                                b.app2(narrow_sub, zpad, frac),
                                                b.app1(narrow_fin, q),
                                                s12,
                                                b.app2(narrow_sub_of_zeros, zpad, tail),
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

    let narrow_widen_sub = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            let two = b.two();
            let c23 = count_lit(b, count_z, count_s, 23);
            b.pi("lm1", ct, |b| {
                b.pi("tail", bl, |b| {
                    let lm1 = b.var("lm1");
                    let tail = b.var("tail");
                    b.arrow(
                        b.id(two, b.app2(count_lt, lm1, c23), b.two_one()),
                        b.arrow(
                            b.id(ct, b.app1(bitlist_len, tail), lm1),
                            b.id(
                                nr,
                                b.app1(narrow_mag, b.app2(widen_sub_dispatch, lm1, tail)),
                                b.app1(narrow_fin, b.app2(prepend_bits, tail, b.c0(bin.pos_one))),
                            ),
                        ),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let nr = b.c0(narrow_ty);
            let two = b.two();
            let crec = b.c_level(count_rec, 0);
            let c23 = count_lit(b, count_z, count_s, 23);
            let c52 = count_lit(b, count_z, count_s, 52);

            let two_disc_local = |b: &Builder<'_>, goal: TermHandle, eq: TermHandle| {
                let z = b.two_zero();
                let o = b.two_one();
                let motive = b.lam("_nd_w", two, |b| {
                    let w = b.var("_nd_w");
                    b.lam("_nd_p", b.id(two, z, w), |b| {
                        let w = b.var("_nd_w");
                        let goal2 = b.shift(goal, 0, 2);
                        let dm = b.lam("_nd_b", two, |b| b.type_n(0));
                        b.case_two(dm, b.id(two, z, z), goal2, w)
                    })
                });
                b.id_elim(motive, b.refl(two, z), o, eq)
            };

            let goal_for = |b: &Builder<'_>, lm1: TermHandle| {
                b.pi("tail", bl, |b| {
                    let lm1 = b.shift(lm1, 0, 1);
                    let tail = b.var("tail");
                    b.arrow(
                        b.id(two, b.app2(count_lt, lm1, c23), b.two_one()),
                        b.arrow(
                            b.id(ct, b.app1(bitlist_len, tail), lm1),
                            b.id(
                                nr,
                                b.app1(narrow_mag, b.app2(widen_sub_dispatch, lm1, tail)),
                                b.app1(narrow_fin, b.app2(prepend_bits, tail, b.c0(bin.pos_one))),
                            ),
                        ),
                    )
                })
            };

            // For a concrete k ∈ 0..=22:
            //   exp64 = 874 + k (concrete!), zpad = 52 - k (concrete!), count_add zpad k = 52 (Refl!)
            let prove_concrete = |b: &Builder<'_>, k: u32| {
                let k_c = count_lit(b, count_z, count_s, k);
                let zpad = count_lit(b, count_z, count_s, 52 - k);
                let exp64 = pos_lit(b, bin, 874 + u128::from(k));
                b.lam("tail", bl, |b| {
                    b.lam("_hlt", b.id(two, b.two_one(), b.two_one()), |b| {
                        let tail = b.var("tail");
                        b.lam("hlen", b.id(ct, b.app1(bitlist_len, tail), k_c), |b| {
                            let tail = b.var("tail");
                            b.apps(
                                b.c0(narrow_sub_roundtrip_case),
                                &[
                                    zpad,
                                    k_c,
                                    exp64,
                                    tail,
                                    b.refl(ct, c52),
                                    b.var("hlen"),
                                    b.lam("f", bl, |b| {
                                        b.refl(nr, b.app2(narrow_sub, zpad, b.var("f")))
                                    }),
                                ],
                            )
                        })
                    })
                })
            };

            fn build_sub_proof(
                b: &Builder<'_>,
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
                k: u32,
                scrut: TermHandle,
                prove_concrete: &impl Fn(&Builder<'_>, u32) -> TermHandle,
                two_disc_local: &impl Fn(&Builder<'_>, TermHandle, TermHandle) -> TermHandle,
            ) -> TermHandle {
                if k == 23 {
                    // lm1 = 23 + rest: count_lt (23 + rest) 23 reduces to `count_lt rest CZ` = Zero!
                    let lm1_term = {
                        let mut t = scrut;
                        for _ in 0..23 {
                            t = b.app1(count_s, t);
                        }
                        t
                    };
                    return b.lam("tail", bl, |b| {
                        let lm1_1 = b.shift(lm1_term, 0, 1);
                        let scrut1 = b.shift(scrut, 0, 1);
                        b.lam(
                            "hlt",
                            b.id(two, b.app2(count_lt, scrut1, b.c0(count_z)), b.two_one()),
                            |b| {
                                let tail = b.var("tail");
                                let lm1_2 = b.shift(lm1_1, 0, 1);
                                let scrut2 = b.shift(scrut1, 0, 1);
                                b.lam("_hlen", b.id(ct, b.app1(bitlist_len, tail), lm1_2), |b| {
                                    let tail = b.var("tail");
                                    let lm1_3 = b.shift(lm1_2, 0, 1);
                                    let scrut3 = b.shift(scrut2, 0, 1);
                                    let goal = b.id(
                                        nr,
                                        b.app1(narrow_mag, b.app2(widen_sub_dispatch, lm1_3, tail)),
                                        b.app1(
                                            narrow_fin,
                                            b.app2(prepend_bits, tail, b.c0(pos_one)),
                                        ),
                                    );
                                    // Case split on scrut3: both CZ and CS _ reduce `count_lt scrut3 CZ` to Zero!
                                    let ms = b.lam("s_", ct, |b| {
                                        b.arrow(
                                            b.id(
                                                two,
                                                b.app2(count_lt, b.var("s_"), b.c0(count_z)),
                                                b.two_one(),
                                            ),
                                            b.shift(goal, 0, 1),
                                        )
                                    });
                                    let bz =
                                        b.lam("h0", b.id(two, b.two_zero(), b.two_one()), |b| {
                                            two_disc_local(b, b.shift(goal, 0, 1), b.var("h0"))
                                        });
                                    let bs = b.lam("j", ct, |b| {
                                        let ih_ty = b.arrow(
                                            b.id(
                                                two,
                                                b.app2(count_lt, b.var("j"), b.c0(count_z)),
                                                b.two_one(),
                                            ),
                                            b.shift(goal, 0, 1),
                                        );
                                        b.lam("_ih", ih_ty, |b| {
                                            b.lam("h0", b.id(two, b.two_zero(), b.two_one()), |b| {
                                                two_disc_local(b, b.shift(goal, 0, 3), b.var("h0"))
                                            })
                                        })
                                    });
                                    b.apps(b.apps(crec, &[ms, bz, bs, scrut3]), &[b.var("hlt")])
                                })
                            },
                        )
                    });
                }
                let mc = b.lam("r_", ct, |b| {
                    let mut lm1 = b.var("r_");
                    for _ in 0..k {
                        lm1 = b.app1(count_s, lm1);
                    }
                    b.pi("tail", bl, |b| {
                        let lm1 = b.shift(lm1, 0, 1);
                        let tail = b.var("tail");
                        b.arrow(
                            b.id(two, b.app2(count_lt, lm1, c23), b.two_one()),
                            b.arrow(
                                b.id(ct, b.app1(bitlist_len, tail), lm1),
                                b.id(
                                    nr,
                                    b.app1(narrow_mag, b.app2(widen_sub_dispatch, lm1, tail)),
                                    b.app1(narrow_fin, b.app2(prepend_bits, tail, b.c0(pos_one))),
                                ),
                            ),
                        )
                    })
                });
                let cz = prove_concrete(b, k);
                let cs = b.lam("rest", ct, |b| {
                    let ih_ty = {
                        let mut lm1 = b.var("rest");
                        for _ in 0..k {
                            lm1 = b.app1(count_s, lm1);
                        }
                        b.pi("tail", bl, |b| {
                            let lm1 = b.shift(lm1, 0, 1);
                            let tail = b.var("tail");
                            b.arrow(
                                b.id(two, b.app2(count_lt, lm1, c23), b.two_one()),
                                b.arrow(
                                    b.id(ct, b.app1(bitlist_len, tail), lm1),
                                    b.id(
                                        nr,
                                        b.app1(narrow_mag, b.app2(widen_sub_dispatch, lm1, tail)),
                                        b.app1(
                                            narrow_fin,
                                            b.app2(prepend_bits, tail, b.c0(pos_one)),
                                        ),
                                    ),
                                ),
                            )
                        })
                    };
                    b.lam("_ih", ih_ty, |b| {
                        build_sub_proof(
                            b,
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
                            k + 1,
                            b.var("rest"),
                            prove_concrete,
                            two_disc_local,
                        )
                    })
                });
                b.apps(crec, &[mc, cz, cs, scrut])
            }

            let _ = goal_for;
            b.lam("lm1", ct, |b| {
                build_sub_proof(
                    b,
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
                    b.var("lm1"),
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
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let nr = b.c0(narrow_ty);
            let c23 = count_lit(b, count_z, count_s, 23);
            let c29 = count_lit(b, count_z, count_s, 29);
            let c7 = count_lit(b, count_z, count_s, 7);
            let zeros29 = b.app1(bitlist_zeros, c29);
            b.pi("exp64", p, |b| {
                b.pi("frac23", bl, |b| {
                    let exp64 = b.var("exp64");
                    let frac23 = b.var("frac23");
                    let w = b.app2(prepend_zeros, c29, b.app2(prepend_bits, frac23, exp64));
                    let f64 = b.app2(bitlist_append, zeros29, frac23);
                    b.arrow(
                        b.id(ct, b.app1(bitlist_len, frac23), c23),
                        b.id(
                            nr,
                            b.app1(narrow_mag, w),
                            b.apps(
                                b.c0(narrow_after_7),
                                &[exp64, f64, b.app2(split_bits, c7, exp64)],
                            ),
                        ),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let nr = b.c0(narrow_ty);
            let c23 = count_lit(b, count_z, count_s, 23);
            let c29 = count_lit(b, count_z, count_s, 29);
            let c52 = count_lit(b, count_z, count_s, 52);
            let zeros29 = b.app1(bitlist_zeros, c29);
            b.lam("exp64", p, |b| {
                b.lam("frac23", bl, |b| {
                    let frac23 = b.var("frac23");
                    b.lam("h23", b.id(ct, b.app1(bitlist_len, frac23), c23), |b| {
                        let exp64 = b.var("exp64");
                        let frac23 = b.var("frac23");
                        let pe = b.app2(prepend_bits, frac23, exp64);
                        let w = b.app2(prepend_zeros, c29, pe);
                        let f64 = b.app2(bitlist_append, zeros29, frac23);
                        let e_ex = b.app2(split_bits_prepend_exact, frac23, exp64);
                        let e_23 = b.transport(
                            ct,
                            b.lam("w", ct, |b| {
                                b.id(
                                    sb,
                                    b.app2(split_bits, b.var("w"), b.shift(pe, 0, 1)),
                                    b.app2(split_full, b.var("exp64"), b.var("frac23")),
                                )
                            }),
                            b.app1(bitlist_len, frac23),
                            c23,
                            b.var("h23"),
                            e_ex,
                        );
                        let e_52 = b.apps(
                            b.c0(split_bits_prepend_zeros_full),
                            &[c29, c23, pe, exp64, frac23, e_23],
                        );
                        b.cong(
                            sb,
                            nr,
                            b.c0(narrow_after_52),
                            b.app2(split_bits, c52, w),
                            b.app2(split_full, exp64, f64),
                            e_52,
                        )
                    })
                })
            })
        },
    )?;

    let narrow_norm_zeros_lemma = push_def(
        arena,
        declarations,
        |b| {
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let nr = b.c0(narrow_ty);
            let c29 = count_lit(b, count_z, count_s, 29);
            let zeros29 = b.app1(bitlist_zeros, c29);
            b.pi("exp32", p, |b| {
                b.pi("frac23", bl, |b| {
                    let exp32 = b.var("exp32");
                    let frac23 = b.var("frac23");
                    let f64 = b.app2(bitlist_append, zeros29, frac23);
                    b.id(
                        nr,
                        b.app2(narrow_norm, exp32, f64),
                        b.app1(narrow_fin, b.app2(prepend_bits, frac23, exp32)),
                    )
                })
            })
        },
        |b| {
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sl = b.c0(sl_ty);
            let nr = b.c0(narrow_ty);
            let ri = b.c0(rem_info_ty);
            let two = b.two();
            let slrec0 = b.c_level(sl_rec, 0);
            let rrec0 = b.c_level(ri_rec, 0);
            let prec0 = b.c_level(bin.pos_rec, 0);
            let c29 = count_lit(b, count_z, count_s, 29);
            let zeros29 = b.app1(bitlist_zeros, c29);
            let inf32_mag = pos_lit(b, bin, 0x7f80_0000);
            b.lam("exp32", p, |b| {
                b.lam("frac23", bl, |b| {
                    let exp32 = b.var("exp32");
                    let frac23 = b.var("frac23");
                    let f64 = b.app2(bitlist_append, zeros29, frac23);
                    let e_sl = b.app2(split_bitlist_zeros, c29, frac23);
                    let f_nn = b.lam("s", sl, |b| {
                        let msl = b.lam("_", sl, |_| nr);
                        let br = b.lam("rem29", bl, |b| {
                            b.lam("hi23", bl, |b| {
                                let mr = b.lam("_", ri, |_| nr);
                                let rbr = b.lam("h", two, |b| {
                                    b.lam("s_", two, |b| {
                                        let mag32 =
                                            b.app2(prepend_bits, b.var("hi23"), b.var("exp32"));
                                        let q_odd = b.apps(
                                            prec0,
                                            &[
                                                b.lam("_", p, |_| two),
                                                b.two_one(),
                                                b.lam("_", p, |b| {
                                                    b.lam("_", two, |b| b.two_zero())
                                                }),
                                                b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                                                mag32,
                                            ],
                                        );
                                        let up =
                                            two_and(b, b.var("h"), two_or(b, b.var("s_"), q_odd));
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
                                b.apps(rrec0, &[mr, rbr, b.app1(bitlist_rem_info, b.var("rem29"))])
                            })
                        });
                        b.apps(slrec0, &[msl, br, b.var("s")])
                    });
                    let s1 = b.cong(
                        sl,
                        nr,
                        f_nn,
                        b.app2(split_bitlist, c29, f64),
                        b.app2(sl_mk, zeros29, frac23),
                        e_sl,
                    );
                    let f_ri = b.lam("r_", ri, |b| {
                        let mr = b.lam("_", ri, |_| nr);
                        let rbr = b.lam("h", two, |b| {
                            b.lam("s_", two, |b| {
                                let mag32 = b.app2(prepend_bits, b.var("frac23"), b.var("exp32"));
                                let q_odd = b.apps(
                                    prec0,
                                    &[
                                        b.lam("_", p, |_| two),
                                        b.two_one(),
                                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_zero())),
                                        b.lam("_", p, |b| b.lam("_", two, |b| b.two_one())),
                                        mag32,
                                    ],
                                );
                                let up = two_and(b, b.var("h"), two_or(b, b.var("s_"), q_odd));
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
                        b.apps(rrec0, &[mr, rbr, b.var("r_")])
                    });
                    let mid = b.apps(f_ri, &[b.app1(bitlist_rem_info, zeros29)]);
                    let s2 = b.cong(
                        ri,
                        nr,
                        f_ri,
                        b.app1(bitlist_rem_info, zeros29),
                        b.app2(ri_mk, b.two_zero(), b.two_zero()),
                        b.app1(rem_info_zeros, c29),
                    );
                    b.trans(
                        nr,
                        b.app2(narrow_norm, exp32, f64),
                        mid,
                        b.app1(narrow_fin, b.app2(prepend_bits, frac23, exp32)),
                        s1,
                        s2,
                    )
                })
            })
        },
    )?;

    let narrow_widen_mag = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin.bin_pos);
            let nr = b.c0(narrow_ty);
            b.pi("mag", p, |b| {
                let mag = b.var("mag");
                b.id(
                    nr,
                    b.app1(narrow_mag, b.app1(widen_mag, mag)),
                    b.app1(narrow_fin, mag),
                )
            })
        },
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let sb = b.c0(split_bits_ty);
            let st = b.c0(strip_ty);
            let sl = b.c0(sl_ty);
            let nr = b.c0(narrow_ty);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            let srec0 = b.c_level(split_bits_rec, 0);
            let srec1 = b.c_level(split_bits_rec, 1);
            let strec0 = b.c_level(strip_rec, 0);
            let strec1 = b.c_level(strip_rec, 1);
            let slrec0 = b.c_level(sl_rec, 0);
            let prec0 = b.c_level(bin.pos_rec, 0);
            let brec0 = b.c_level(bin.bin_int_rec, 0);
            let c23 = count_lit(b, count_z, count_s, 23);
            let c29 = count_lit(b, count_z, count_s, 29);
            let c7 = count_lit(b, count_z, count_s, 7);
            let p7 = pos_lit(b, bin, 7);
            let p8 = pos_lit(b, bin, 8);
            let zeros29 = b.app1(bitlist_zeros, c29);

            let step_52_to_7 =
                |b: &Builder<'_>, exp64: TermHandle, frac23: TermHandle, h23: TermHandle| {
                    b.apps(b.c0(narrow_52_to_7_lemma), &[exp64, frac23, h23])
                };

            let step_narrow_norm = |b: &Builder<'_>, exp32: TermHandle, frac23: TermHandle| {
                b.app2(narrow_norm_zeros_lemma, exp32, frac23)
            };

            let spec_23 = |b: &Builder<'_>, mag: TermHandle, s: TermHandle| {
                let ms = b.lam("_", sb, |b| b.type_n(0));
                let br_s = b.lam("q", p, |b| {
                    let q = b.var("q");
                    b.sigma("_1", b.id(p, q, b.shift(mag, 0, 1)), |b| {
                        b.id(
                            two,
                            b.app2(count_lt, b.app1(strip_len, b.shift(q, 0, 1)), c23),
                            b.two_one(),
                        )
                    })
                });
                let br_f = b.lam("hi", p, |b| {
                    b.lam("lo", bl, |b| {
                        let hi = b.var("hi");
                        let lo = b.var("lo");
                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, lo), c23), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(lo, 0, 1), b.shift(hi, 0, 1)),
                                b.shift(mag, 0, 3),
                            )
                        })
                    })
                });
                b.apps(srec1, &[ms, br_s, br_f, s])
            };

            let spec_7 = |b: &Builder<'_>, exp32: TermHandle, s: TermHandle| {
                let ms = b.lam("_", sb, |b| b.type_n(0));
                let br_s = b.lam("q", p, |b| {
                    let q = b.var("q");
                    b.sigma("_1", b.id(p, q, b.shift(exp32, 0, 1)), |b| {
                        b.id(
                            two,
                            b.app2(count_lt, b.app1(strip_len, b.shift(q, 0, 1)), c7),
                            b.two_one(),
                        )
                    })
                });
                let br_f = b.lam("hi", p, |b| {
                    b.lam("lo", bl, |b| {
                        let hi = b.var("hi");
                        let lo = b.var("lo");
                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, lo), c7), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(lo, 0, 1), b.shift(hi, 0, 1)),
                                b.shift(exp32, 0, 3),
                            )
                        })
                    })
                });
                b.apps(srec1, &[ms, br_s, br_f, s])
            };

            b.lam("mag", p, |b| {
                let mag = b.var("mag");
                // Eliminate `split_bits 23 mag` carrying its spec!
                let ms23 = b.lam("s23", sb, |b| {
                    let mag1 = b.shift(mag, 0, 1);
                    let s23 = b.var("s23");
                    let w_s23 = {
                        // Body of widen_mag applied to s23
                        let ms = b.lam("_", sb, |_| p);
                        let br_s = b.lam("q", p, |b| {
                            let mst = b.lam("_", st, |_| p);
                            let br = b.lam("tail", bl, |b| {
                                b.lam("lm1", ct, |b| {
                                    b.app2(widen_sub_dispatch, b.var("lm1"), b.var("tail"))
                                })
                            });
                            b.apps(strec0, &[mst, br, b.app1(strip_msb, b.var("q"))])
                        });
                        let br_f = b.lam("exp32", p, |b| {
                            b.lam("frac23", bl, |b| {
                                let ms7 = b.lam("_", sb, |_| p);
                                let e_small = b.lam("e7", p, |b| {
                                    let exp64 = b.app2(
                                        prepend_bits,
                                        b.app2(pad_to_bits, c7, b.var("e7")),
                                        p7,
                                    );
                                    b.app2(
                                        prepend_zeros,
                                        c29,
                                        b.app2(prepend_bits, b.var("frac23"), exp64),
                                    )
                                });
                                let e_full = b.lam("hi_e", p, |b| {
                                    b.lam("low7", bl, |b| {
                                        let mp = b.lam("_", p, |_| p);
                                        let h1 = {
                                            let cm = b.lam("_", two, |_| p);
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
                                        let h_gt1 = |b: &Builder<'_>, ctor: u32| {
                                            b.lam("r", p, |b| {
                                                b.lam("_ih", p, |b| {
                                                    let exp64 = b.app2(
                                                        prepend_bits,
                                                        b.var("low7"),
                                                        shl4(b, b.app1(ctor, b.var("r"))),
                                                    );
                                                    b.app2(
                                                        prepend_zeros,
                                                        c29,
                                                        b.app2(
                                                            prepend_bits,
                                                            b.var("frac23"),
                                                            exp64,
                                                        ),
                                                    )
                                                })
                                            })
                                        };
                                        b.apps(
                                            prec0,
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
                                    srec0,
                                    &[ms7, e_small, e_full, b.app2(split_bits, c7, b.var("exp32"))],
                                )
                            })
                        });
                        b.apps(srec0, &[ms, br_s, br_f, s23])
                    };
                    b.arrow(
                        spec_23(b, mag1, s23),
                        b.id(nr, b.app1(narrow_mag, w_s23), b.app1(narrow_fin, mag1)),
                    )
                });

                // Branch 1: Subnormal `SSmall q`
                let br23_s = b.lam("q", p, |b| {
                    let q = b.var("q");
                    let mag = b.var("mag");
                    let h_ty = b.sigma("_1", b.id(p, q, mag), |b| {
                        b.id(
                            two,
                            b.app2(count_lt, b.app1(strip_len, b.shift(q, 0, 1)), c23),
                            b.two_one(),
                        )
                    });
                    b.lam("h23", h_ty, |b| {
                        let q = b.var("q");
                        let h23 = b.var("h23");
                        // Eliminate `strip_msb q` carrying `strip_msb_spec q`!
                        let mst = b.lam("st_", st, |b| {
                            let q = b.var("q");
                            let mag = b.var("mag");
                            let st_ = b.var("st_");
                            let w_st = b.apps(
                                strec0,
                                &[
                                    b.lam("_", st, |_| p),
                                    b.lam("t", bl, |b| {
                                        b.lam("c", ct, |b| {
                                            b.app2(widen_sub_dispatch, b.var("c"), b.var("t"))
                                        })
                                    }),
                                    st_,
                                ],
                            );
                            let sl_st = b.apps(
                                strec0,
                                &[
                                    b.lam("_", st, |_| ct),
                                    b.lam("_t", bl, |b| b.lam("c", ct, |b| b.var("c"))),
                                    st_,
                                ],
                            );
                            let sp_st = b.apps(
                                strec1,
                                &[
                                    b.lam("_", st, |b| b.type_n(0)),
                                    b.lam("t", bl, |b| {
                                        b.lam("c", ct, |b| {
                                            let t = b.var("t");
                                            let c = b.var("c");
                                            let q2 = b.shift(q, 0, 2);
                                            b.sigma(
                                                "_1",
                                                b.id(ct, b.app1(bitlist_len, t), c),
                                                |b| {
                                                    b.id(
                                                        p,
                                                        b.app2(
                                                            prepend_bits,
                                                            b.shift(t, 0, 1),
                                                            b.c0(bin.pos_one),
                                                        ),
                                                        b.shift(q2, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    }),
                                    st_,
                                ],
                            );
                            b.arrow(
                                b.id(two, b.app2(count_lt, sl_st, c23), b.two_one()),
                                b.arrow(
                                    sp_st,
                                    b.id(nr, b.app1(narrow_mag, w_st), b.app1(narrow_fin, mag)),
                                ),
                            )
                        });
                        let br_st = b.lam("t", bl, |b| {
                            b.lam("c", ct, |b| {
                                let t = b.var("t");
                                let c = b.var("c");
                                let q = b.var("q");
                                let hlt_ty = b.id(two, b.app2(count_lt, c, c23), b.two_one());
                                let hsp_ty =
                                    b.sigma("_1", b.id(ct, b.app1(bitlist_len, t), c), |b| {
                                        b.id(
                                            p,
                                            b.app2(
                                                prepend_bits,
                                                b.shift(t, 0, 1),
                                                b.c0(bin.pos_one),
                                            ),
                                            b.shift(q, 0, 1),
                                        )
                                    });
                                b.lam("hlt", hlt_ty, |b| {
                                    b.lam("hsp", b.shift(hsp_ty, 0, 1), |b| {
                                        let t = b.var("t");
                                        let c = b.var("c");
                                        let q = b.var("q");
                                        let mag = b.var("mag");
                                        let hsp = b.var("hsp");
                                        let s1 = b.apps(
                                            b.c0(narrow_widen_sub),
                                            &[c, t, b.var("hlt"), b.fst(hsp)],
                                        );
                                        let pt1 = b.app2(prepend_bits, t, b.c0(bin.pos_one));
                                        let f = b.lam("_z", p, |b| b.app1(narrow_fin, b.var("_z")));
                                        let s2 = b.cong(p, nr, f, pt1, q, b.snd(hsp));
                                        let s3 = b.cong(p, nr, f, q, mag, b.fst(b.var("h23")));
                                        b.trans_chain(
                                            nr,
                                            b.app1(narrow_mag, b.app2(widen_sub_dispatch, c, t)),
                                            &[
                                                (b.app1(narrow_fin, pt1), s1),
                                                (b.app1(narrow_fin, q), s2),
                                                (b.app1(narrow_fin, mag), s3),
                                            ],
                                        )
                                    })
                                })
                            })
                        });
                        b.apps(
                            b.apps(strec0, &[mst, br_st, b.app1(strip_msb, q)]),
                            &[b.snd(h23), b.app1(strip_msb_spec, q)],
                        )
                    })
                });

                // Branch 2: `SFull exp32 frac23`
                let build_ms7 = |b: &Builder<'_>| {
                    b.lam("s7", sb, |b| {
                        let exp32 = b.var("exp32");
                        let mag = b.var("mag");
                        let s7 = b.var("s7");
                        let m = b.lam("_", sb, |_| p);
                        let e_s = b.lam("e7", p, |b| {
                            let exp64 =
                                b.app2(prepend_bits, b.app2(pad_to_bits, c7, b.var("e7")), p7);
                            b.app2(
                                prepend_zeros,
                                c29,
                                b.app2(prepend_bits, b.var("frac23"), exp64),
                            )
                        });
                        let e_f = bind_lams(b, &[("hi_e", p), ("low7", bl)], |b| {
                            let mp = b.lam("_", p, |_| p);
                            let cm = b.lam("_", two, |_| p);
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
                                    b.app2(prepend_bits, b.var("low7"), shl4(b, b.c0(bin.pos_one))),
                                ),
                            );
                            let h1 =
                                b.case_two(cm, norm, junk, b.app1(bitlist_all_one, b.var("low7")));
                            let h_gt1 = |b: &Builder<'_>, ctor: u32| {
                                bind_lams(b, &[("r", p), ("_ih", p)], |b| {
                                    let exp64 = b.app2(
                                        prepend_bits,
                                        b.var("low7"),
                                        shl4(b, b.app1(ctor, b.var("r"))),
                                    );
                                    b.app2(
                                        prepend_zeros,
                                        c29,
                                        b.app2(prepend_bits, b.var("frac23"), exp64),
                                    )
                                })
                            };
                            b.apps(
                                prec0,
                                &[
                                    mp,
                                    h1,
                                    h_gt1(b, bin.pos_x0),
                                    h_gt1(b, bin.pos_x1),
                                    b.var("hi_e"),
                                ],
                            )
                        });
                        let w_s7 = b.apps(srec0, &[m, e_s, e_f, s7]);
                        b.arrow(
                            spec_7(b, exp32, s7),
                            b.id(nr, b.app1(narrow_mag, w_s7), b.app1(narrow_fin, mag)),
                        )
                    })
                };

                let build_br7_s = |b: &Builder<'_>| {
                    b.lam("e7", p, |b| {
                        let e7 = b.var("e7");
                        let exp32 = b.var("exp32");
                        let h7_ty = b.sigma("_1", b.id(p, e7, exp32), |b| {
                            b.id(
                                two,
                                b.app2(count_lt, b.app1(strip_len, b.shift(e7, 0, 1)), c7),
                                b.two_one(),
                            )
                        });
                        b.lam("h7", h7_ty, |b| {
                            let e7 = b.var("e7");
                            let exp32 = b.var("exp32");
                            let frac23 = b.var("frac23");
                            let mag = b.var("mag");
                            let h23 = b.var("h23");
                            let h7 = b.var("h7");
                            let pad7 = b.app2(pad_to_bits, c7, e7);
                            let exp64 = b.app2(prepend_bits, pad7, p7);
                            let f64 = b.app2(bitlist_append, zeros29, frac23);
                            let w = b.app2(prepend_zeros, c29, b.app2(prepend_bits, frac23, exp64));

                            let s1 = step_52_to_7(b, exp64, frac23, b.fst(h23));
                            let e_sp7_ex = b.app2(split_bits_prepend_exact, pad7, p7);
                            let e_sp7 = b.transport(
                                ct,
                                b.lam("w_", ct, |b| {
                                    b.id(
                                        sb,
                                        b.app2(split_bits, b.var("w_"), b.shift(exp64, 0, 1)),
                                        b.app2(split_full, p7, b.shift(pad7, 0, 1)),
                                    )
                                }),
                                b.app1(bitlist_len, pad7),
                                c7,
                                b.app2(pad_to_bits_len, c7, e7),
                                e_sp7_ex,
                            );
                            let s2 = b.cong(
                                sb,
                                nr,
                                b.lam("s", sb, |b| {
                                    b.apps(
                                        b.c0(narrow_after_7),
                                        &[b.shift(exp64, 0, 1), b.shift(f64, 0, 1), b.var("s")],
                                    )
                                }),
                                b.app2(split_bits, c7, exp64),
                                b.app2(split_full, p7, pad7),
                                e_sp7,
                            );
                            let e_b2b = b.apps(b.c0(bitlist_to_bin_pad), &[c7, e7, b.snd(h7)]);
                            let f_br7 = b.lam("z", bi, |b| {
                                let f64_1 = b.shift(f64, 0, 1);
                                let mb = b.lam("_", bi, |_| nr);
                                let c30 = count_lit(b, count_z, count_s, 30);
                                b.apps(
                                    brec0,
                                    &[
                                        mb,
                                        b.app2(narrow_sub, c30, f64_1),
                                        b.lam("e_", p, |b| {
                                            b.app2(narrow_norm, b.var("e_"), b.shift(f64_1, 0, 1))
                                        }),
                                        b.lam("_", p, |b| b.c0(narrow_zero)),
                                        b.var("z"),
                                    ],
                                )
                            });
                            let s3 = b.cong(
                                bi,
                                nr,
                                f_br7,
                                b.app1(bitlist_to_bin, pad7),
                                b.app1(bin.bin_pos_ctor, e7),
                                e_b2b,
                            );
                            let s4 = step_narrow_norm(b, e7, frac23);
                            let s5 = b.cong(
                                p,
                                nr,
                                b.lam("e_", p, |b| {
                                    b.app1(
                                        narrow_fin,
                                        b.app2(prepend_bits, b.shift(frac23, 0, 1), b.var("e_")),
                                    )
                                }),
                                e7,
                                exp32,
                                b.fst(h7),
                            );
                            let s6 = b.cong(
                                p,
                                nr,
                                b.c0(narrow_fin),
                                b.app2(prepend_bits, frac23, exp32),
                                mag,
                                b.snd(h23),
                            );
                            b.trans_chain(
                                nr,
                                b.app1(narrow_mag, w),
                                &[
                                    (
                                        b.apps(
                                            b.c0(narrow_after_7),
                                            &[exp64, f64, b.app2(split_bits, c7, exp64)],
                                        ),
                                        s1,
                                    ),
                                    (
                                        b.apps(
                                            b.c0(narrow_after_7),
                                            &[exp64, f64, b.app2(split_full, p7, pad7)],
                                        ),
                                        s2,
                                    ),
                                    (b.app2(narrow_norm, e7, f64), s3),
                                    (b.app1(narrow_fin, b.app2(prepend_bits, frac23, e7)), s4),
                                    (b.app1(narrow_fin, b.app2(prepend_bits, frac23, exp32)), s5),
                                    (b.app1(narrow_fin, mag), s6),
                                ],
                            )
                        })
                    })
                };

                let prove_junk = |b: &Builder<'_>, top: TermHandle, h_eq_exp32: TermHandle| {
                    let low7 = b.var("low7");
                    let frac23 = b.var("frac23");
                    let exp32 = b.var("exp32");
                    let mag = b.var("mag");
                    let h23 = b.var("h23");
                    let h7 = b.var("h7");
                    let hi64 = shl4(b, top);
                    let exp64 = b.app2(prepend_bits, low7, hi64);
                    let f64 = b.app2(bitlist_append, zeros29, frac23);
                    let w = b.app2(prepend_zeros, c29, b.app2(prepend_bits, frac23, exp64));
                    let s1 = step_52_to_7(b, exp64, frac23, b.fst(h23));
                    let e_sp7_ex = b.app2(split_bits_prepend_exact, low7, hi64);
                    let e_sp7 = b.transport(
                        ct,
                        b.lam("w_", ct, |b| {
                            b.id(
                                sb,
                                b.app2(split_bits, b.var("w_"), b.shift(exp64, 0, 1)),
                                b.app2(split_full, b.shift(hi64, 0, 1), b.shift(low7, 0, 1)),
                            )
                        }),
                        b.app1(bitlist_len, low7),
                        c7,
                        b.fst(h7),
                        e_sp7_ex,
                    );
                    let s2 = b.cong(
                        sb,
                        nr,
                        b.lam("s", sb, |b| {
                            b.apps(
                                b.c0(narrow_after_7),
                                &[b.shift(exp64, 0, 1), b.shift(f64, 0, 1), b.var("s")],
                            )
                        }),
                        b.app2(split_bits, c7, exp64),
                        b.app2(split_full, hi64, low7),
                        e_sp7,
                    );
                    let e_sl = b.app2(split_bitlist_zeros, c29, frac23);
                    let f_j = b.lam("s", sl, |b| {
                        let low7_1 = b.shift(low7, 0, 1);
                        let top_1 = b.shift(top, 0, 1);
                        let msl = b.lam("_", sl, |_| nr);
                        let br = bind_lams(b, &[("_r", bl), ("hi23", bl)], |b| {
                            let e32 =
                                b.app2(prepend_bits, b.shift(low7_1, 0, 2), b.shift(top_1, 0, 2));
                            b.app1(narrow_fin, b.app2(prepend_bits, b.var("hi23"), e32))
                        });
                        b.apps(slrec0, &[msl, br, b.var("s")])
                    });
                    let s3 = b.cong(
                        sl,
                        nr,
                        f_j,
                        b.app2(split_bitlist, c29, f64),
                        b.app2(sl_mk, zeros29, frac23),
                        e_sl,
                    );
                    let e_built = b.app2(prepend_bits, low7, top);
                    let s4 = b.cong(
                        p,
                        nr,
                        b.lam("e_", p, |b| {
                            b.app1(
                                narrow_fin,
                                b.app2(prepend_bits, b.shift(frac23, 0, 1), b.var("e_")),
                            )
                        }),
                        e_built,
                        exp32,
                        h_eq_exp32,
                    );
                    let s5 = b.cong(
                        p,
                        nr,
                        b.c0(narrow_fin),
                        b.app2(prepend_bits, frac23, exp32),
                        mag,
                        b.snd(h23),
                    );
                    b.trans_chain(
                        nr,
                        b.app1(narrow_mag, w),
                        &[
                            (
                                b.apps(
                                    b.c0(narrow_after_7),
                                    &[exp64, f64, b.app2(split_bits, c7, exp64)],
                                ),
                                s1,
                            ),
                            (
                                b.apps(
                                    b.c0(narrow_after_7),
                                    &[exp64, f64, b.app2(split_full, hi64, low7)],
                                ),
                                s2,
                            ),
                            (
                                b.app1(narrow_fin, b.app2(prepend_bits, frac23, e_built)),
                                s3,
                            ),
                            (b.app1(narrow_fin, b.app2(prepend_bits, frac23, exp32)), s4),
                            (b.app1(narrow_fin, mag), s5),
                        ],
                    )
                };

                let build_br_one_br0 = |b: &Builder<'_>, ao: TermHandle| {
                    b.lam("hao", b.id(two, ao, b.two_zero()), |b| {
                        let low7 = b.var("low7");
                        let frac23 = b.var("frac23");
                        let exp32 = b.var("exp32");
                        let mag = b.var("mag");
                        let h23 = b.var("h23");
                        let h7 = b.var("h7");
                        let exp64 = b.app2(prepend_bits, low7, p8);
                        let f64 = b.app2(bitlist_append, zeros29, frac23);
                        let w = b.app2(prepend_zeros, c29, b.app2(prepend_bits, frac23, exp64));
                        let s1 = step_52_to_7(b, exp64, frac23, b.fst(h23));
                        let e_sp7_ex = b.app2(split_bits_prepend_exact, low7, p8);
                        let e_sp7 = b.transport(
                            ct,
                            b.lam("w_", ct, |b| {
                                b.id(
                                    sb,
                                    b.app2(split_bits, b.var("w_"), b.shift(exp64, 0, 1)),
                                    b.app2(split_full, p8, b.shift(low7, 0, 1)),
                                )
                            }),
                            b.app1(bitlist_len, low7),
                            c7,
                            b.fst(h7),
                            e_sp7_ex,
                        );
                        let s2 = b.cong(
                            sb,
                            nr,
                            b.lam("s", sb, |b| {
                                b.apps(
                                    b.c0(narrow_after_7),
                                    &[b.shift(exp64, 0, 1), b.shift(f64, 0, 1), b.var("s")],
                                )
                            }),
                            b.app2(split_bits, c7, exp64),
                            b.app2(split_full, p8, low7),
                            e_sp7,
                        );
                        let e_built = b.app2(prepend_bits, low7, b.c0(bin.pos_one));
                        let f_b8 = b.lam("b_", two, |b| {
                            b.case_two(
                                b.lam("_", two, |_| nr),
                                b.app2(narrow_norm, b.shift(e_built, 0, 1), b.shift(f64, 0, 1)),
                                b.c0(narrow_inf),
                                b.var("b_"),
                            )
                        });
                        let s3 = b.cong(
                            two,
                            nr,
                            f_b8,
                            b.app1(bitlist_all_one, low7),
                            b.two_zero(),
                            b.var("hao"),
                        );
                        let s4 = step_narrow_norm(b, e_built, frac23);
                        let s5 = b.cong(
                            p,
                            nr,
                            b.lam("e_", p, |b| {
                                b.app1(
                                    narrow_fin,
                                    b.app2(prepend_bits, b.shift(frac23, 0, 1), b.var("e_")),
                                )
                            }),
                            e_built,
                            exp32,
                            b.var("heq"),
                        );
                        let s6 = b.cong(
                            p,
                            nr,
                            b.c0(narrow_fin),
                            b.app2(prepend_bits, frac23, exp32),
                            mag,
                            b.snd(h23),
                        );
                        b.trans_chain(
                            nr,
                            b.app1(narrow_mag, w),
                            &[
                                (
                                    b.apps(
                                        b.c0(narrow_after_7),
                                        &[exp64, f64, b.app2(split_bits, c7, exp64)],
                                    ),
                                    s1,
                                ),
                                (
                                    b.apps(
                                        b.c0(narrow_after_7),
                                        &[exp64, f64, b.app2(split_full, p8, low7)],
                                    ),
                                    s2,
                                ),
                                (b.app2(narrow_norm, e_built, f64), s3),
                                (
                                    b.app1(narrow_fin, b.app2(prepend_bits, frac23, e_built)),
                                    s4,
                                ),
                                (b.app1(narrow_fin, b.app2(prepend_bits, frac23, exp32)), s5),
                                (b.app1(narrow_fin, mag), s6),
                            ],
                        )
                    })
                };

                let build_br7_f = |b: &Builder<'_>| {
                    bind_lams(b, &[("hi_e", p), ("low7", bl)], |b| {
                        let hi_e = b.var("hi_e");
                        let low7 = b.var("low7");
                        let exp32 = b.var("exp32");
                        let h7_ty = b.sigma("_1", b.id(ct, b.app1(bitlist_len, low7), c7), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(low7, 0, 1), b.shift(hi_e, 0, 1)),
                                b.shift(exp32, 0, 1),
                            )
                        });
                        b.lam("h7", h7_ty, |b| {
                            let m_hi = b.lam("hi_", p, |b| {
                                let hi_ = b.var("hi_");
                                let low7 = b.var("low7");
                                let frac23 = b.var("frac23");
                                let exp32 = b.var("exp32");
                                let mag = b.var("mag");
                                let mp = b.lam("_", p, |_| p);
                                let cm = b.lam("_", two, |_| p);
                                let norm = b.app2(
                                    prepend_zeros,
                                    c29,
                                    b.app2(prepend_bits, frac23, b.app2(prepend_bits, low7, p8)),
                                );
                                let junk = b.app2(
                                    prepend_zeros,
                                    c29,
                                    b.app2(
                                        prepend_bits,
                                        frac23,
                                        b.app2(prepend_bits, low7, shl4(b, b.c0(bin.pos_one))),
                                    ),
                                );
                                let h1 = b.case_two(cm, norm, junk, b.app1(bitlist_all_one, low7));
                                let h_gt1 = |b: &Builder<'_>, ctor: u32| {
                                    bind_lams(b, &[("r", p), ("_ih", p)], |b| {
                                        let exp64 = b.app2(
                                            prepend_bits,
                                            b.var("low7"),
                                            shl4(b, b.app1(ctor, b.var("r"))),
                                        );
                                        b.app2(
                                            prepend_zeros,
                                            c29,
                                            b.app2(prepend_bits, b.var("frac23"), exp64),
                                        )
                                    })
                                };
                                let w_hi = b.apps(
                                    prec0,
                                    &[mp, h1, h_gt1(b, bin.pos_x0), h_gt1(b, bin.pos_x1), hi_],
                                );
                                b.arrow(
                                    b.id(p, b.app2(prepend_bits, low7, hi_), exp32),
                                    b.id(nr, b.app1(narrow_mag, w_hi), b.app1(narrow_fin, mag)),
                                )
                            });
                            let heq_one_ty = b.id(
                                p,
                                b.app2(prepend_bits, b.var("low7"), b.c0(bin.pos_one)),
                                b.var("exp32"),
                            );
                            let br_one = b.lam("heq", heq_one_ty, |b| {
                                let low7 = b.var("low7");
                                let frac23 = b.var("frac23");
                                let mag = b.var("mag");
                                let ao = b.app1(bitlist_all_one, low7);
                                let norm_w = b.app2(
                                    prepend_zeros,
                                    c29,
                                    b.app2(prepend_bits, frac23, b.app2(prepend_bits, low7, p8)),
                                );
                                let junk_w = b.app2(
                                    prepend_zeros,
                                    c29,
                                    b.app2(
                                        prepend_bits,
                                        frac23,
                                        b.app2(prepend_bits, low7, shl4(b, b.c0(bin.pos_one))),
                                    ),
                                );
                                let cm = b.lam("b_", two, |b| {
                                    let b_ = b.var("b_");
                                    let w_b = b.case_two(
                                        b.lam("_", two, |_| p),
                                        b.shift(norm_w, 0, 1),
                                        b.shift(junk_w, 0, 1),
                                        b_,
                                    );
                                    b.arrow(
                                        b.id(two, b.shift(ao, 0, 1), b_),
                                        b.id(
                                            nr,
                                            b.app1(narrow_mag, w_b),
                                            b.app1(narrow_fin, b.shift(mag, 0, 1)),
                                        ),
                                    )
                                });
                                let br0 = build_br_one_br0(b, ao);
                                let br1 = b.lam("_hao", b.id(two, ao, b.two_one()), |b| {
                                    prove_junk(b, b.c0(bin.pos_one), b.var("heq"))
                                });
                                b.apps(b.case_two(cm, br0, br1, ao), &[b.refl(two, ao)])
                            });
                            let br_gt1 = |b: &Builder<'_>, ctor: u32| {
                                b.lam("r", p, |b| {
                                    let ih_ty = b.apps(b.shift(m_hi, 0, 1), &[b.var("r")]);
                                    b.lam("_ih", ih_ty, |b| {
                                        let top = b.app1(ctor, b.var("r"));
                                        let eq_ty = b.id(
                                            p,
                                            b.app2(prepend_bits, b.var("low7"), top),
                                            b.var("exp32"),
                                        );
                                        b.lam("heq", eq_ty, |b| {
                                            prove_junk(b, b.app1(ctor, b.var("r")), b.var("heq"))
                                        })
                                    })
                                })
                            };
                            b.apps(
                                b.apps(
                                    prec0,
                                    &[
                                        m_hi,
                                        br_one,
                                        br_gt1(b, bin.pos_x0),
                                        br_gt1(b, bin.pos_x1),
                                        b.var("hi_e"),
                                    ],
                                ),
                                &[b.snd(b.var("h7"))],
                            )
                        })
                    })
                };

                let br23_f = bind_lams(b, &[("exp32", p), ("frac23", bl)], |b| {
                    let exp32 = b.var("exp32");
                    let frac23 = b.var("frac23");
                    let mag = b.var("mag");
                    let h_ty = b.sigma("_1", b.id(ct, b.app1(bitlist_len, frac23), c23), |b| {
                        b.id(
                            p,
                            b.app2(prepend_bits, b.shift(frac23, 0, 1), b.shift(exp32, 0, 1)),
                            b.shift(mag, 0, 1),
                        )
                    });
                    b.lam("h23", h_ty, |b| {
                        let exp32 = b.var("exp32");
                        let ms7 = build_ms7(b);
                        let br7_s = build_br7_s(b);
                        let br7_f = build_br7_f(b);
                        b.apps(
                            b.apps(srec0, &[ms7, br7_s, br7_f, b.app2(split_bits, c7, exp32)]),
                            &[b.app2(split_bits_spec, c7, exp32)],
                        )
                    })
                });

                b.apps(
                    b.apps(srec0, &[ms23, br23_s, br23_f, b.app2(split_bits, c23, mag)]),
                    &[b.app2(split_bits_spec, c23, mag)],
                )
            })
        },
    )?;

    // (m) `ieee_narrow_widen_32 : Π(x : IeeeMeaning). Id IeeeMeaning (ieee_narrow_64_to_32 (ieee_widen_32_to_64 x)) x`
    let ieee_narrow_widen_32 = push_def(
        arena,
        declarations,
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            b.pi("x", m, |b| {
                let x = b.var("x");
                b.id(
                    m,
                    b.app1(ieee_narrow_64_to_32, b.app1(ieee_widen_32_to_64, x)),
                    x,
                )
            })
        },
        |b| {
            let m = b.c0(ieee.ieee_meaning);
            let bi = b.c0(bin.bin_int);
            let p = b.c0(bin.bin_pos);
            let nr = b.c0(narrow_ty);
            let irec = b.c_level(ieee.ieee_meaning_rec, 0);
            let brec = b.c_level(bin.bin_int_rec, 0);
            b.lam("x", m, |b| {
                let mm = b.lam("x_", m, |b| {
                    let x = b.var("x_");
                    b.id(
                        m,
                        b.app1(ieee_narrow_64_to_32, b.app1(ieee_widen_32_to_64, x)),
                        x,
                    )
                });
                let c_fin = b.lam("q", bi, |b| {
                    let mb = b.lam("q_", bi, |b| {
                        let x = b.app1(ieee.ieee_finite, b.var("q_"));
                        b.id(
                            m,
                            b.app1(ieee_narrow_64_to_32, b.app1(ieee_widen_32_to_64, x)),
                            x,
                        )
                    });
                    let cz = b.refl(m, b.app1(ieee.ieee_finite, b.c0(bin.bin_zero)));
                    let cp = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let f = b.lam("r", nr, |b| {
                            b.app2(wrap_narrow_res, b.two_zero(), b.var("r"))
                        });
                        b.cong(
                            nr,
                            m,
                            f,
                            b.app1(narrow_mag, b.app1(widen_mag, a)),
                            b.app1(narrow_fin, a),
                            b.app1(narrow_widen_mag, a),
                        )
                    });
                    let cn = b.lam("a", p, |b| {
                        let a = b.var("a");
                        let f = b.lam("r", nr, |b| {
                            b.app2(wrap_narrow_res, b.two_one(), b.var("r"))
                        });
                        b.cong(
                            nr,
                            m,
                            f,
                            b.app1(narrow_mag, b.app1(widen_mag, a)),
                            b.app1(narrow_fin, a),
                            b.app1(narrow_widen_mag, a),
                        )
                    });
                    b.apps(brec, &[mb, cz, cp, cn, b.var("q")])
                });
                b.apps(
                    irec,
                    &[
                        mm,
                        b.refl(m, b.c0(ieee.ieee_nan)),
                        b.refl(m, b.c0(ieee.ieee_neg_inf)),
                        b.refl(m, b.c0(ieee.ieee_pos_inf)),
                        b.refl(m, b.c0(ieee.ieee_neg_zero)),
                        c_fin,
                        b.var("x"),
                    ],
                )
            })
        },
    )?;

    Some(IeeeNarrowWidenLaw {
        ieee_narrow_widen_32,
    })
}

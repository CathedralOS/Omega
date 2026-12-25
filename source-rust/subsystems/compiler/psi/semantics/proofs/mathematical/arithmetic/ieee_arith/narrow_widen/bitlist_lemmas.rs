// Emits generic BitList, Count, and SplitBits lemmas used by the IEEE-754 narrow-widen roundtrip proof.

use super::*;

pub(super) struct BitlistLemmas {
    pub(super) bitlist_len: u32,                   // BitList -> Count
    pub(super) bitlist_append: u32,                // BitList -> BitList -> BitList
    pub(super) split_bits_prepend_exact: u32, // split_bits (len lo) (prepend_bits lo hi) = SFull hi lo
    pub(super) bitlist_zeros: u32,            // Count -> BitList of all B0
    pub(super) count_add: u32,                // Count -> Count -> Count
    pub(super) split_bits_prepend_zeros_full: u32, // lifts SFull across n prepended zero bits
    pub(super) prepend_bits_zeros_append: u32, // prepend_bits (zeros n ++ lo) hi = prepend_zeros n (prepend_bits lo hi)
    pub(super) split_bitlist_zeros: u32, // split_bitlist n (zeros n ++ lo) = MkSL (zeros n) lo
    pub(super) strip_msb_spec: u32, // strip_msb q produces tail with len = c and prepend_bits tail 1 = q
    pub(super) count_lt: u32,       // Count -> Count -> Two strict order
    pub(super) strip_len: u32,      // BinPos -> Count (bit length minus 1)
    pub(super) split_bits_spec: u32, // characterizes both SSmall and SFull branches of split_bits
    pub(super) pad_to_bits_len: u32, // bitlist_len (pad_to_bits n q) = n
    pub(super) bitlist_to_bin_pad: u32, // bitlist_to_bin (pad_to_bits n q) = BPos q when strip_len q < n
    pub(super) rem_info_zeros: u32,     // bitlist_rem_info (bitlist_zeros n) = MkRI Zero Zero
}

pub(super) fn emit_bitlist_lemmas(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    basic: IeeeBasicOps,
) -> Option<BitlistLemmas> {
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
        strip_ty,
        strip_mk,
        strip_rec,
        sl_ty,
        sl_mk,
        sl_rec,
        rem_info_ty,
        ri_mk,
        strip_msb,
        split_bitlist,
        bitlist_to_bin,
        pad_to_bits,
        bitlist_rem_info,
        ..
    } = basic;
    // (a) `bitlist_len : BitList -> Count` (used in the spec of `split_bits` and `strip_msb`)
    let bitlist_len = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bit_list), builder.c0(count)),
        |builder| {
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("l", bl, |builder| {
                let motive = builder.lam("_", bl, |_| ct);
                let step = |builder: &Builder<'_>| {
                    builder.lam("_t", bl, |builder| {
                        builder.lam("ih", ct, |builder| builder.app1(count_s, builder.var("ih")))
                    })
                };
                builder.apps(
                    rec,
                    &[
                        motive,
                        builder.c0(count_z),
                        step(builder),
                        step(builder),
                        builder.var("l"),
                    ],
                )
            })
        },
    )?;

    // (b) `bitlist_append : BitList -> BitList -> BitList`
    let bitlist_append = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(bit_list),
                builder.arrow(builder.c0(bit_list), builder.c0(bit_list)),
            )
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let rec = builder.c_level(bit_list_rec, 0);
            builder.lam("a", bl, |builder| {
                builder.lam("y", bl, |builder| {
                    let motive = builder.lam("_", bl, |_| bl);
                    let c0 = builder.lam("_t", bl, |builder| {
                        builder.lam("ih", bl, |builder| builder.app1(bit_0, builder.var("ih")))
                    });
                    let c1 = builder.lam("_t", bl, |builder| {
                        builder.lam("ih", bl, |builder| builder.app1(bit_1, builder.var("ih")))
                    });
                    builder.apps(rec, &[motive, builder.var("y"), c0, c1, builder.var("a")])
                })
            })
        },
    )?;

    // (c) `split_bits_prepend_exact` :
    //     Π(lo : BitList) (hi : BinPos). Id SplitBits (split_bits (bitlist_len lo) (prepend_bits lo hi)) (SFull hi lo)
    #[rustfmt::skip]
    let split_bits_prepend_exact = push_def(
        arena,
        declarations,
        |builder| {
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            builder.pi("lo", bl, |builder| {
                builder.pi("hi", pos_type, |builder| {
                    let low_term = builder.var("lo");
                    let high_term = builder.var("hi");
                    builder.id(
                        sb,
                        builder.app2(
                            split_bits,
                            builder.app1(bitlist_len, low_term),
                            builder.app2(prepend_bits, low_term, high_term),
                        ),
                        builder.app2(split_full, high_term, low_term),
                    )
                })
            })
        },
        |builder| {
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let sb = builder.c0(split_bits_ty);
            let brec = builder.c_level(bit_list_rec, 0);
            let srec = builder.c_level(split_bits_rec, 0);
            builder.lam("lo", bl, |builder| {
                let motive = builder.lam("lo_", bl, |builder| {
                    builder.pi("hi", pos_type, |builder| {
                        let low_term = builder.var("lo_");
                        let high_term = builder.var("hi");
                        builder.id(
                            sb,
                            builder.app2(
                                split_bits,
                                builder.app1(bitlist_len, low_term),
                                builder.app2(prepend_bits, low_term, high_term),
                            ),
                            builder.app2(split_full, high_term, low_term),
                        )
                    })
                });
                let cnil = builder.lam("hi", pos_type, |builder| {
                    builder.refl(sb, builder.app2(split_full, builder.var("hi"), builder.c0(bit_nil)))
                });
                let step = |builder: &Builder<'_>, bit1: bool| {
                    let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                    let bctor = if bit1 { bit_1 } else { bit_0 };
                    builder.lam("t", bl, |builder| {
                        let ih_ty = builder.pi("hi", pos_type, |builder| {
                            let tail_term = builder.var("t");
                            let high_term = builder.var("hi");
                            builder.id(
                                sb,
                                builder.app2(
                                    split_bits,
                                    builder.app1(bitlist_len, tail_term),
                                    builder.app2(prepend_bits, tail_term, high_term),
                                ),
                                builder.app2(split_full, high_term, tail_term),
                            )
                        });
                        builder.lam("ih", ih_ty, |builder| {
                            builder.lam("hi", pos_type, |builder| {
                                let tail_term = builder.var("t");
                                let high_term = builder.var("hi");
                                let inner = builder.app2(
                                    split_bits,
                                    builder.app1(bitlist_len, tail_term),
                                    builder.app2(prepend_bits, tail_term, high_term),
                                );
                                let step_fn = builder.lam("s", sb, |builder| {
                                    let ms = builder.lam("_", sb, |_| sb);
                                    builder.apps(
                                        srec,
                                        &[
                                            ms,
                                            builder.lam("q", pos_type, |builder| {
                                                builder.app1(split_small, builder.app1(pctor, builder.var("q")))
                                            }),
                                            builder.lam("h", pos_type, |builder| {
                                                builder.lam("l", bl, |builder| {
                                                    builder.app2(
                                                        split_full,
                                                        builder.var("h"),
                                                        builder.app1(bctor, builder.var("l")),
                                                    )
                                                })
                                            }),
                                            builder.var("s"),
                                        ],
                                    )
                                });
                                builder.cong(
                                    sb,
                                    sb,
                                    step_fn,
                                    inner,
                                    builder.app2(split_full, high_term, tail_term),
                                    builder.apps(builder.var("ih"), &[high_term]),
                                )
                            })
                        })
                    })
                };
                builder.apps(brec, &[motive, cnil, step(builder, false), step(builder, true), builder.var("lo")])
            })
        },
    )?;

    // (d) `split_bits_prepend_zeros` :
    //     Π(n : Count) (x : BinPos) (k : Count).
    //       split_bits (count_add n k) (prepend_zeros n x) -> reduces by stripping n zeros!
    //     Specifically: `split_bits_step_zero`:
    //     Π(n : Count) (x : BinPos) (hi : BinPos) (lo : BitList).
    //       Id SplitBits (split_bits n x) (SFull hi lo) ->
    //       Id SplitBits (split_bits (CS n) (PX0 x)) (SFull hi (B0 lo))
    //     and `split_bits_zeros_exact`:
    //     Π(n : Count) (x : BinPos).
    //       Id SplitBits (split_bits n (prepend_zeros n x)) (SFull x (bitlist_zeros n))
    let bitlist_zeros = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(count), builder.c0(bit_list)),
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let crec = builder.c_level(count_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("_", ct, |_| bl);
                builder.apps(
                    crec,
                    &[
                        motive,
                        builder.c0(bit_nil),
                        builder.lam("_k", ct, |builder| {
                            builder.lam("ih", bl, |builder| builder.app1(bit_0, builder.var("ih")))
                        }),
                        builder.var("n"),
                    ],
                )
            })
        },
    )?;

    let count_add = push_def(
        arena,
        declarations,
        |builder| {
            builder.arrow(
                builder.c0(count),
                builder.arrow(builder.c0(count), builder.c0(count)),
            )
        },
        |builder| {
            let ct = builder.c0(count);
            let crec = builder.c_level(count_rec, 0);
            builder.lam("a", ct, |builder| {
                builder.lam("y", ct, |builder| {
                    let motive = builder.lam("_", ct, |_| ct);
                    builder.apps(
                        crec,
                        &[
                            motive,
                            builder.var("y"),
                            builder.lam("_k", ct, |builder| {
                                builder.lam("ih", ct, |builder| {
                                    builder.app1(count_s, builder.var("ih"))
                                })
                            }),
                            builder.var("a"),
                        ],
                    )
                })
            })
        },
    )?;

    // `split_bits_prepend_zeros_full` :
    //   Π(n k : Count) (x hi : BinPos) (lo : BitList).
    //     Id SplitBits (split_bits k x) (SFull hi lo) ->
    //     Id SplitBits (split_bits (count_add n k) (prepend_zeros n x)) (SFull hi (bitlist_append (bitlist_zeros n) lo))
    #[rustfmt::skip]
    let split_bits_prepend_zeros_full = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            builder.pi("n", ct, |builder| {
                builder.pi("k", ct, |builder| {
                    builder.pi("x", pos_type, |builder| {
                        builder.pi("hi", pos_type, |builder| {
                            builder.pi("lo", bl, |builder| {
                                let count_arg = builder.var("n");
                                let remaining_count = builder.var("k");
                                let value_term = builder.var("x");
                                let high_term = builder.var("hi");
                                let low_term = builder.var("lo");
                                builder.arrow(
                                    builder.id(sb, builder.app2(split_bits, remaining_count, value_term), builder.app2(split_full, high_term, low_term)),
                                    builder.id(
                                        sb,
                                        builder.app2(
                                            split_bits,
                                            builder.app2(count_add, count_arg, remaining_count),
                                            builder.app2(prepend_zeros, count_arg, value_term),
                                        ),
                                        builder.app2(
                                            split_full,
                                            high_term,
                                            builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                                        ),
                                    ),
                                )
                            })
                        })
                    })
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            let crec = builder.c_level(count_rec, 0);
            let srec = builder.c_level(split_bits_rec, 0);
            let tail = |builder: &Builder<'_>, count_arg: TermHandle| {
                builder.pi("k", ct, |builder| {
                    builder.pi("x", pos_type, |builder| {
                        builder.pi("hi", pos_type, |builder| {
                            builder.pi("lo", bl, |builder| {
                                let count_arg = builder.shift(count_arg, 0, 4);
                                let remaining_count = builder.var("k");
                                let value_term = builder.var("x");
                                let high_term = builder.var("hi");
                                let low_term = builder.var("lo");
                                builder.arrow(
                                    builder.id(sb, builder.app2(split_bits, remaining_count, value_term), builder.app2(split_full, high_term, low_term)),
                                    builder.id(
                                        sb,
                                        builder.app2(
                                            split_bits,
                                            builder.app2(count_add, count_arg, remaining_count),
                                            builder.app2(prepend_zeros, count_arg, value_term),
                                        ),
                                        builder.app2(
                                            split_full,
                                            high_term,
                                            builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                                        ),
                                    ),
                                )
                            })
                        })
                    })
                })
            };
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| tail(builder, builder.var("n_")));
                let cz = builder.lam("k", ct, |builder| {
                    builder.lam("x", pos_type, |builder| {
                        builder.lam("hi", pos_type, |builder| {
                            builder.lam("lo", bl, |builder| {
                                let h_ty = builder.id(
                                    sb,
                                    builder.app2(split_bits, builder.var("k"), builder.var("x")),
                                    builder.app2(split_full, builder.var("hi"), builder.var("lo")),
                                );
                                builder.lam("h", h_ty, |builder| builder.var("h"))
                            })
                        })
                    })
                });
                let cs = builder.lam("j", ct, |builder| {
                    let ih_ty = tail(builder, builder.var("j"));
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("k", ct, |builder| {
                            builder.lam("x", pos_type, |builder| {
                                builder.lam("hi", pos_type, |builder| {
                                    builder.lam("lo", bl, |builder| {
                                        let h_ty = builder.id(
                                            sb,
                                            builder.app2(split_bits, builder.var("k"), builder.var("x")),
                                            builder.app2(split_full, builder.var("hi"), builder.var("lo")),
                                        );
                                        builder.lam("h", h_ty, |builder| {
                                            let inner_count = builder.var("j");
                                            let remaining_count = builder.var("k");
                                            let value_term = builder.var("x");
                                            let high_term = builder.var("hi");
                                            let low_term = builder.var("lo");
                                            let inner_eq =
                                                builder.apps(builder.var("ih"), &[remaining_count, value_term, high_term, low_term, builder.var("h")]);
                                            let inner_l = builder.app2(
                                                split_bits,
                                                builder.app2(count_add, inner_count, remaining_count),
                                                builder.app2(prepend_zeros, inner_count, value_term),
                                            );
                                            let inner_r = builder.app2(
                                                split_full,
                                                high_term,
                                                builder.app2(
                                                    bitlist_append,
                                                    builder.app1(bitlist_zeros, inner_count),
                                                    low_term,
                                                ),
                                            );
                                            let step_fn = builder.lam("s", sb, |builder| {
                                                let ms = builder.lam("_", sb, |_| sb);
                                                builder.apps(
                                                    srec,
                                                    &[
                                                        ms,
                                                        builder.lam("q", pos_type, |builder| {
                                                            builder.app1(
                                                                split_small,
                                                                builder.app1(bin.pos_x0, builder.var("q")),
                                                            )
                                                        }),
                                                        builder.lam("h_", pos_type, |builder| {
                                                            builder.lam("l_", bl, |builder| {
                                                                builder.app2(
                                                                    split_full,
                                                                    builder.var("h_"),
                                                                    builder.app1(bit_0, builder.var("l_")),
                                                                )
                                                            })
                                                        }),
                                                        builder.var("s"),
                                                    ],
                                                )
                                            });
                                            builder.cong(sb, sb, step_fn, inner_l, inner_r, inner_eq)
                                        })
                                    })
                                })
                            })
                        })
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // (e) `prepend_bits_append` :
    //     Π(a b : BitList) (hi : BinPos).
    //       Id BinPos (prepend_bits (bitlist_append a b) hi) (prepend_bits a (prepend_bits b hi))
    //     Wait: for `bitlist_zeros n`: `prepend_bits (bitlist_append (bitlist_zeros n) lo) hi = prepend_zeros n (prepend_bits lo hi)`!
    #[rustfmt::skip]
    let prepend_bits_zeros_append = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            builder.pi("n", ct, |builder| {
                builder.pi("lo", bl, |builder| {
                    builder.pi("hi", pos_type, |builder| {
                        let count_arg = builder.var("n");
                        let low_term = builder.var("lo");
                        let high_term = builder.var("hi");
                        builder.id(
                            pos_type,
                            builder.app2(
                                prepend_bits,
                                builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                                high_term,
                            ),
                            builder.app2(prepend_zeros, count_arg, builder.app2(prepend_bits, low_term, high_term)),
                        )
                    })
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let pos_type = builder.c0(bin.bin_pos);
            let crec = builder.c_level(count_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.pi("lo", bl, |builder| {
                        builder.pi("hi", pos_type, |builder| {
                            let count_arg = builder.var("n_");
                            let low_term = builder.var("lo");
                            let high_term = builder.var("hi");
                            builder.id(
                                pos_type,
                                builder.app2(
                                    prepend_bits,
                                    builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                                    high_term,
                                ),
                                builder.app2(prepend_zeros, count_arg, builder.app2(prepend_bits, low_term, high_term)),
                            )
                        })
                    })
                });
                let cz = builder.lam("lo", bl, |builder| {
                    builder.lam("hi", pos_type, |builder| {
                        builder.refl(pos_type, builder.app2(prepend_bits, builder.var("lo"), builder.var("hi")))
                    })
                });
                let cs = builder.lam("j", ct, |builder| {
                    let ih_ty = builder.pi("lo", bl, |builder| {
                        builder.pi("hi", pos_type, |builder| {
                            let inner_count = builder.var("j");
                            let low_term = builder.var("lo");
                            let high_term = builder.var("hi");
                            builder.id(
                                pos_type,
                                builder.app2(
                                    prepend_bits,
                                    builder.app2(bitlist_append, builder.app1(bitlist_zeros, inner_count), low_term),
                                    high_term,
                                ),
                                builder.app2(prepend_zeros, inner_count, builder.app2(prepend_bits, low_term, high_term)),
                            )
                        })
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("lo", bl, |builder| {
                            builder.lam("hi", pos_type, |builder| {
                                let inner_count = builder.var("j");
                                let low_term = builder.var("lo");
                                let high_term = builder.var("hi");
                                let step_fn = builder.lam("_z", pos_type, |builder| builder.app1(bin.pos_x0, builder.var("_z")));
                                builder.cong(
                                    pos_type,
                                    pos_type,
                                    step_fn,
                                    builder.app2(
                                        prepend_bits,
                                        builder.app2(bitlist_append, builder.app1(bitlist_zeros, inner_count), low_term),
                                        high_term,
                                    ),
                                    builder.app2(prepend_zeros, inner_count, builder.app2(prepend_bits, low_term, high_term)),
                                    builder.apps(builder.var("ih"), &[low_term, high_term]),
                                )
                            })
                        })
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // (f) `split_bitlist_zeros` :
    //     Π(n : Count) (lo : BitList).
    //       Id SplitList (split_bitlist n (bitlist_append (bitlist_zeros n) lo)) (MkSL (bitlist_zeros n) lo)
    #[rustfmt::skip]
    let split_bitlist_zeros = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let sl = builder.c0(sl_ty);
            builder.pi("n", ct, |builder| {
                builder.pi("lo", bl, |builder| {
                    let count_arg = builder.var("n");
                    let low_term = builder.var("lo");
                    builder.id(
                        sl,
                        builder.app2(
                            split_bitlist,
                            count_arg,
                            builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                        ),
                        builder.app2(sl_mk, builder.app1(bitlist_zeros, count_arg), low_term),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let sl = builder.c0(sl_ty);
            let crec = builder.c_level(count_rec, 0);
            let srec = builder.c_level(sl_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.pi("lo", bl, |builder| {
                        let count_arg = builder.var("n_");
                        let low_term = builder.var("lo");
                        builder.id(
                            sl,
                            builder.app2(
                                split_bitlist,
                                count_arg,
                                builder.app2(bitlist_append, builder.app1(bitlist_zeros, count_arg), low_term),
                            ),
                            builder.app2(sl_mk, builder.app1(bitlist_zeros, count_arg), low_term),
                        )
                    })
                });
                let cz = builder.lam("lo", bl, |builder| {
                    builder.refl(sl, builder.app2(sl_mk, builder.c0(bit_nil), builder.var("lo")))
                });
                let cs = builder.lam("j", ct, |builder| {
                    let ih_ty = builder.pi("lo", bl, |builder| {
                        let inner_count = builder.var("j");
                        let low_term = builder.var("lo");
                        builder.id(
                            sl,
                            builder.app2(
                                split_bitlist,
                                inner_count,
                                builder.app2(bitlist_append, builder.app1(bitlist_zeros, inner_count), low_term),
                            ),
                            builder.app2(sl_mk, builder.app1(bitlist_zeros, inner_count), low_term),
                        )
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("lo", bl, |builder| {
                            let inner_count = builder.var("j");
                            let low_term = builder.var("lo");
                            let step_fn = builder.lam("s", sl, |builder| {
                                let ms = builder.lam("_", sl, |_| sl);
                                builder.apps(
                                    srec,
                                    &[
                                        ms,
                                        builder.lam("l", bl, |builder| {
                                            builder.lam("h", bl, |builder| {
                                                builder.app2(sl_mk, builder.app1(bit_0, builder.var("l")), builder.var("h"))
                                            })
                                        }),
                                        builder.var("s"),
                                    ],
                                )
                            });
                            builder.cong(
                                sl,
                                sl,
                                step_fn,
                                builder.app2(
                                    split_bitlist,
                                    inner_count,
                                    builder.app2(bitlist_append, builder.app1(bitlist_zeros, inner_count), low_term),
                                ),
                                builder.app2(sl_mk, builder.app1(bitlist_zeros, inner_count), low_term),
                                builder.apps(builder.var("ih"), &[low_term]),
                            )
                        })
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // (g) `split_bits_spec` :
    //     Π(n : Count) (x : BinPos).
    //       match split_bits n x with
    //       | SSmall q => Id BinPos q x
    //       | SFull hi lo => Σ(_ : Id Count (bitlist_len lo) n). Id BinPos (prepend_bits lo hi) x
    //     Plus for `SSmall q`: `strip_msb q` satisfies `len(tail) == lm1`, `lm1 < n`, `prepend_bits tail POne = q`!
    //     Actually even simpler: prove `strip_msb_spec` AND `split_bits_spec` cleanly in 2 tiny lemmas!
    #[rustfmt::skip]
    let strip_msb_spec = push_def(
        arena,
        declarations,
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let st = builder.c0(strip_ty);
            let srec = builder.c_level(strip_rec, 1);
            builder.pi("q", pos_type, |builder| {
                let prefix_term = builder.var("q");
                let ms = builder.lam("_", st, |builder| builder.type_n(0));
                let br = builder.lam("t", bl, |builder| {
                    builder.lam("c", ct, |builder| {
                        let tail_term = builder.var("t");
                        let count_term = builder.var("c");
                        let q2 = builder.shift(prefix_term, 0, 2);
                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, tail_term), count_term), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(tail_term, 0, 1), builder.c0(bin.pos_one)),
                                builder.shift(q2, 0, 1),
                            )
                        })
                    })
                });
                builder.apps(srec, &[ms, br, builder.app1(strip_msb, prefix_term)])
            })
        },
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let ct = builder.c0(count);
            let st = builder.c0(strip_ty);
            let prec = builder.c_level(bin.pos_rec, 0);
            let srec0 = builder.c_level(strip_rec, 0);
            let srec1 = builder.c_level(strip_rec, 1);
            let spec_ty = |builder: &Builder<'_>, prefix_term: TermHandle| {
                let ms = builder.lam("_", st, |builder| builder.type_n(0));
                let br = builder.lam("t", bl, |builder| {
                    builder.lam("c", ct, |builder| {
                        let tail_term = builder.var("t");
                        let count_term = builder.var("c");
                        let q2 = builder.shift(prefix_term, 0, 2);
                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, tail_term), count_term), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(tail_term, 0, 1), builder.c0(bin.pos_one)),
                                builder.shift(q2, 0, 1),
                            )
                        })
                    })
                });
                builder.apps(srec1, &[ms, br, builder.app1(strip_msb, prefix_term)])
            };
            builder.lam("q", pos_type, |builder| {
                let mp = builder.lam("q_", pos_type, |builder| spec_ty(builder, builder.var("q_")));
                let c1 = builder.ascribe(
                    spec_ty(builder, builder.c0(bin.pos_one)),
                    builder.pair(builder.refl(ct, builder.c0(count_z)), builder.refl(pos_type, builder.c0(bin.pos_one))),
                );
                let step = |builder: &Builder<'_>, bit1: bool| {
                    let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                    let bctor = if bit1 { bit_1 } else { bit_0 };
                    builder.lam("r", pos_type, |builder| {
                        let ih_ty = spec_ty(builder, builder.var("r"));
                        builder.lam("ih", ih_ty, |builder| {
                            let rest_term = builder.var("r");
                            // Eliminate `strip_msb r`!
                            let ms = builder.lam("s_", st, |builder| {
                                let r1 = builder.shift(rest_term, 0, 1);
                                let s_ = builder.var("s_");
                                let in_spec = {
                                    let m1 = builder.lam("_", st, |builder| builder.type_n(0));
                                    let br1 = builder.lam("t", bl, |builder| {
                                        builder.lam("c", ct, |builder| {
                                            let tail_term = builder.var("t");
                                            let count_term = builder.var("c");
                                            let r3 = builder.shift(r1, 0, 2);
                                            builder.sigma(
                                                "_1",
                                                builder.id(ct, builder.app1(bitlist_len, tail_term), count_term),
                                                |builder| {
                                                    builder.id(
                                                        pos_type,
                                                        builder.app2(
                                                            prepend_bits,
                                                            builder.shift(tail_term, 0, 1),
                                                            builder.c0(bin.pos_one),
                                                        ),
                                                        builder.shift(r3, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    builder.apps(srec1, &[m1, br1, s_])
                                };
                                let out_s = {
                                    let m0 = builder.lam("_", st, |_| st);
                                    let br0 = builder.lam("t", bl, |builder| {
                                        builder.lam("c", ct, |builder| {
                                            builder.app2(
                                                strip_mk,
                                                builder.app1(bctor, builder.var("t")),
                                                builder.app1(count_s, builder.var("c")),
                                            )
                                        })
                                    });
                                    builder.apps(srec0, &[m0, br0, s_])
                                };
                                let out_spec = {
                                    let m1 = builder.lam("_", st, |builder| builder.type_n(0));
                                    let br1 = builder.lam("t", bl, |builder| {
                                        builder.lam("c", ct, |builder| {
                                            let tail_term = builder.var("t");
                                            let count_term = builder.var("c");
                                            let xr = builder.app1(pctor, builder.shift(r1, 0, 2));
                                            builder.sigma(
                                                "_1",
                                                builder.id(ct, builder.app1(bitlist_len, tail_term), count_term),
                                                |builder| {
                                                    builder.id(
                                                        pos_type,
                                                        builder.app2(
                                                            prepend_bits,
                                                            builder.shift(tail_term, 0, 1),
                                                            builder.c0(bin.pos_one),
                                                        ),
                                                        builder.shift(xr, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    builder.apps(srec1, &[m1, br1, out_s])
                                };
                                builder.arrow(in_spec, out_spec)
                            });
                            let br = builder.lam("t", bl, |builder| {
                                builder.lam("c", ct, |builder| {
                                    let tail_term = builder.var("t");
                                    let count_term = builder.var("c");
                                    let rest_term = builder.var("r");
                                    let in_ty =
                                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, tail_term), count_term), |builder| {
                                            builder.id(
                                                pos_type,
                                                builder.app2(
                                                    prepend_bits,
                                                    builder.shift(tail_term, 0, 1),
                                                    builder.c0(bin.pos_one),
                                                ),
                                                builder.shift(rest_term, 0, 1),
                                            )
                                        });
                                    builder.lam("h", in_ty, |builder| {
                                        let tail_term = builder.var("t");
                                        let count_term = builder.var("c");
                                        let rest_term = builder.var("r");
                                        let head_term = builder.var("h");
                                        let fc = builder.lam("_z", ct, |builder| builder.app1(count_s, builder.var("_z")));
                                        let p1 =
                                            builder.cong(ct, ct, fc, builder.app1(bitlist_len, tail_term), count_term, builder.fst(head_term));
                                        let fp = builder.lam("_z", pos_type, |builder| builder.app1(pctor, builder.var("_z")));
                                        let p2 = builder.cong(
                                            pos_type,
                                            pos_type,
                                            fp,
                                            builder.app2(prepend_bits, tail_term, builder.c0(bin.pos_one)),
                                            rest_term,
                                            builder.snd(head_term),
                                        );
                                        let out_ty = builder.sigma(
                                            "_1",
                                            builder.id(
                                                ct,
                                                builder.app1(count_s, builder.app1(bitlist_len, tail_term)),
                                                builder.app1(count_s, count_term),
                                            ),
                                            |builder| {
                                                builder.id(
                                                    pos_type,
                                                    builder.app1(
                                                        pctor,
                                                        builder.app2(
                                                            prepend_bits,
                                                            builder.shift(tail_term, 0, 1),
                                                            builder.c0(bin.pos_one),
                                                        ),
                                                    ),
                                                    builder.app1(pctor, builder.shift(rest_term, 0, 1)),
                                                )
                                            },
                                        );
                                        builder.ascribe(out_ty, builder.pair(p1, p2))
                                    })
                                })
                            });
                            builder.apps(
                                builder.apps(srec0, &[ms, br, builder.app1(strip_msb, rest_term)]),
                                &[builder.var("ih")],
                            )
                        })
                    })
                };
                builder.apps(prec, &[mp, c1, step(builder, false), step(builder, true), builder.var("q")])
            })
        },
    )?;

    // (h) `count_lt : Count -> Count -> Two` + `split_bits_spec`:
    //     For `split_bits n x`:
    //     - `SSmall q` => `(Id BinPos q x) × (count_lt (strip_len q) n = One)`
    //     - `SFull hi lo` => `(Id Count (bitlist_len lo) n) × (Id BinPos (prepend_bits lo hi) x)`
    #[rustfmt::skip]
    let count_lt = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(count), builder.arrow(builder.c0(count), builder.two())),
        |builder| {
            let ct = builder.c0(count);
            let two = builder.two();
            let crec = builder.c_level(count_rec, 0);
            let ma = builder.lam("_", ct, |_| builder.arrow(ct, two));
            let mb = builder.lam("_", ct, |_| two);
            let cz = builder.lam("y", ct, |builder| {
                builder.apps(
                    crec,
                    &[
                        mb,
                        builder.two_zero(),
                        builder.lam("_j", ct, |builder| builder.lam("_ih", two, |builder| builder.two_one())),
                        builder.var("y"),
                    ],
                )
            });
            let cs = builder.lam("_i", ct, |builder| {
                builder.lam("ih", builder.arrow(ct, two), |builder| {
                    builder.lam("y", ct, |builder| {
                        builder.apps(
                            crec,
                            &[
                                mb,
                                builder.two_zero(),
                                builder.lam("j", ct, |builder| {
                                    builder.lam("_ihy", two, |builder| builder.apps(builder.var("ih"), &[builder.var("j")]))
                                }),
                                builder.var("y"),
                            ],
                        )
                    })
                })
            });
            builder.lam("x", ct, |builder| builder.apps(crec, &[ma, cz, cs, builder.var("x")]))
        },
    )?;

    let strip_len = push_def(
        arena,
        declarations,
        |builder| builder.arrow(builder.c0(bin.bin_pos), builder.c0(count)),
        |builder| {
            let pos_type = builder.c0(bin.bin_pos);
            let ct = builder.c0(count);
            let bl = builder.c0(bit_list);
            let st = builder.c0(strip_ty);
            let srec = builder.c_level(strip_rec, 0);
            builder.lam("q", pos_type, |builder| {
                let motive = builder.lam("_", st, |_| ct);
                let br = builder.lam("_t", bl, |builder| {
                    builder.lam("c", ct, |builder| builder.var("c"))
                });
                builder.apps(
                    srec,
                    &[motive, br, builder.app1(strip_msb, builder.var("q"))],
                )
            })
        },
    )?;

    #[rustfmt::skip]
    let split_bits_spec = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            let two = builder.two();
            let srec1 = builder.c_level(split_bits_rec, 1);
            builder.pi("n", ct, |builder| {
                builder.pi("x", pos_type, |builder| {
                    let count_arg = builder.var("n");
                    let value_term = builder.var("x");
                    let ms = builder.lam("_", sb, |builder| builder.type_n(0));
                    let br_s = builder.lam("q", pos_type, |builder| {
                        let prefix_term = builder.var("q");
                        let n1 = builder.shift(count_arg, 0, 1);
                        let x1 = builder.shift(value_term, 0, 1);
                        builder.sigma("_1", builder.id(pos_type, prefix_term, x1), |builder| {
                            builder.id(
                                two,
                                builder.app2(
                                    count_lt,
                                    builder.app1(strip_len, builder.shift(prefix_term, 0, 1)),
                                    builder.shift(n1, 0, 1),
                                ),
                                builder.two_one(),
                            )
                        })
                    });
                    let br_f = builder.lam("hi", pos_type, |builder| {
                        builder.lam("lo", bl, |builder| {
                            let high_term = builder.var("hi");
                            let low_term = builder.var("lo");
                            let n2 = builder.shift(count_arg, 0, 2);
                            let x2 = builder.shift(value_term, 0, 2);
                            builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, low_term), n2), |builder| {
                                builder.id(
                                    pos_type,
                                    builder.app2(prepend_bits, builder.shift(low_term, 0, 1), builder.shift(high_term, 0, 1)),
                                    builder.shift(x2, 0, 1),
                                )
                            })
                        })
                    });
                    builder.apps(srec1, &[ms, br_s, br_f, builder.app2(split_bits, count_arg, value_term)])
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bl = builder.c0(bit_list);
            let sb = builder.c0(split_bits_ty);
            let st = builder.c0(strip_ty);
            let two = builder.two();
            let crec = builder.c_level(count_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let srec0 = builder.c_level(split_bits_rec, 0);
            let srec1 = builder.c_level(split_bits_rec, 1);
            let strec0 = builder.c_level(strip_rec, 0);
            let spec_of = |builder: &Builder<'_>, count_arg: TermHandle, value_term: TermHandle, s: TermHandle| {
                let ms = builder.lam("_", sb, |builder| builder.type_n(0));
                let br_s = builder.lam("q", pos_type, |builder| {
                    let prefix_term = builder.var("q");
                    let n1 = builder.shift(count_arg, 0, 1);
                    let x1 = builder.shift(value_term, 0, 1);
                    builder.sigma("_1", builder.id(pos_type, prefix_term, x1), |builder| {
                        builder.id(
                            two,
                            builder.app2(
                                count_lt,
                                builder.app1(strip_len, builder.shift(prefix_term, 0, 1)),
                                builder.shift(n1, 0, 1),
                            ),
                            builder.two_one(),
                        )
                    })
                });
                let br_f = builder.lam("hi", pos_type, |builder| {
                    builder.lam("lo", bl, |builder| {
                        let high_term = builder.var("hi");
                        let low_term = builder.var("lo");
                        let n2 = builder.shift(count_arg, 0, 2);
                        let x2 = builder.shift(value_term, 0, 2);
                        builder.sigma("_1", builder.id(ct, builder.app1(bitlist_len, low_term), n2), |builder| {
                            builder.id(
                                pos_type,
                                builder.app2(prepend_bits, builder.shift(low_term, 0, 1), builder.shift(high_term, 0, 1)),
                                builder.shift(x2, 0, 1),
                            )
                        })
                    })
                });
                builder.apps(srec1, &[ms, br_s, br_f, s])
            };
            builder.lam("n", ct, |builder| {
                let mc = builder.lam("n_", ct, |builder| {
                    builder.pi("x", pos_type, |builder| {
                        let count_arg = builder.var("n_");
                        let value_term = builder.var("x");
                        spec_of(builder, count_arg, value_term, builder.app2(split_bits, count_arg, value_term))
                    })
                });
                let cz = builder.lam("x", pos_type, |builder| {
                    let value_term = builder.var("x");
                    let ty = builder.sigma("_1", builder.id(ct, builder.c0(count_z), builder.c0(count_z)), |builder| {
                        builder.id(pos_type, builder.shift(value_term, 0, 1), builder.shift(value_term, 0, 1))
                    });
                    builder.ascribe(ty, builder.pair(builder.refl(ct, builder.c0(count_z)), builder.refl(pos_type, value_term)))
                });
                let cs = builder.lam("k", ct, |builder| {
                    let ih_ty = builder.pi("x", pos_type, |builder| {
                        let remaining_count = builder.var("k");
                        let value_term = builder.var("x");
                        spec_of(builder, remaining_count, value_term, builder.app2(split_bits, remaining_count, value_term))
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("x", pos_type, |builder| {
                            let mp = builder.lam("x_", pos_type, |builder| {
                                let sn = builder.app1(count_s, builder.var("k"));
                                let value_term = builder.var("x_");
                                spec_of(builder, sn, value_term, builder.app2(split_bits, sn, value_term))
                            });
                            // x = POne: SSmall POne -> (Refl, Refl : count_lt CZ (CS k) = One)
                            let p1 = {
                                let ty = builder.sigma(
                                    "_1",
                                    builder.id(pos_type, builder.c0(bin.pos_one), builder.c0(bin.pos_one)),
                                    |builder| {
                                        builder.id(
                                            two,
                                            builder.app2(
                                                count_lt,
                                                builder.c0(count_z),
                                                builder.app1(count_s, builder.var("k")),
                                            ),
                                            builder.two_one(),
                                        )
                                    },
                                );
                                builder.ascribe(
                                    ty,
                                    builder.pair(builder.refl(pos_type, builder.c0(bin.pos_one)), builder.refl(two, builder.two_one())),
                                )
                            };
                            let step = |builder: &Builder<'_>, bit1: bool| {
                                let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                                let bctor = if bit1 { bit_1 } else { bit_0 };
                                builder.lam("r", pos_type, |builder| {
                                    let _ihp_ty = spec_of(
                                        builder,
                                        builder.app1(count_s, builder.var("k")),
                                        builder.var("r"),
                                        builder.app2(split_bits, builder.app1(count_s, builder.var("k")), builder.var("r")),
                                    );
                                    builder.lam("_ihp", _ihp_ty, |builder| {
                                        let remaining_count = builder.var("k");
                                        let rest_term = builder.var("r");
                                        let ms = builder.lam("s_", sb, |builder| {
                                            let remaining_count = builder.var("k");
                                            let rest_term = builder.var("r");
                                            let s_ = builder.var("s_");
                                            let mapped = builder.apps(
                                                srec0,
                                                &[
                                                    builder.lam("_", sb, |_| sb),
                                                    builder.lam("q", pos_type, |builder| {
                                                        builder.app1(
                                                            split_small,
                                                            builder.app1(pctor, builder.var("q")),
                                                        )
                                                    }),
                                                    builder.lam("hi", pos_type, |builder| {
                                                        builder.lam("lo", bl, |builder| {
                                                            builder.app2(
                                                                split_full,
                                                                builder.var("hi"),
                                                                builder.app1(bctor, builder.var("lo")),
                                                            )
                                                        })
                                                    }),
                                                    s_,
                                                ],
                                            );
                                            builder.arrow(
                                                spec_of(builder, remaining_count, rest_term, s_),
                                                spec_of(
                                                    builder,
                                                    builder.app1(count_s, remaining_count),
                                                    builder.app1(pctor, rest_term),
                                                    mapped,
                                                ),
                                            )
                                        });
                                        let br_s = builder.lam("q", pos_type, |builder| {
                                            let prefix_term = builder.var("q");
                                            let remaining_count = builder.var("k");
                                            let rest_term = builder.var("r");
                                            let in_ty = builder.sigma("_1", builder.id(pos_type, prefix_term, rest_term), |builder| {
                                                builder.id(
                                                    two,
                                                    builder.app2(
                                                        count_lt,
                                                        builder.app1(strip_len, builder.shift(prefix_term, 0, 1)),
                                                        builder.shift(remaining_count, 0, 1),
                                                    ),
                                                    builder.two_one(),
                                                )
                                            });
                                            builder.lam("h", in_ty, |builder| {
                                                let prefix_term = builder.var("q");
                                                let remaining_count = builder.var("k");
                                                let rest_term = builder.var("r");
                                                let head_term = builder.var("h");
                                                let fp =
                                                    builder.lam("_z", pos_type, |builder| builder.app1(pctor, builder.var("_z")));
                                                let p1 = builder.cong(pos_type, pos_type, fp, prefix_term, rest_term, builder.fst(head_term));
                                                // Need: strip_len (pctor q) = CS (strip_len q)
                                                // By case split on `strip_msb q`:
                                                let sl_eq = {
                                                    let mst = builder.lam("st_", st, |builder| {
                                                        let st_ = builder.var("st_");
                                                        let lhs = builder.apps(
                                                            strec0,
                                                            &[
                                                                builder.lam("_", st, |_| ct),
                                                                builder.lam("_t", bl, |builder| {
                                                                    builder.lam("c", ct, |builder| builder.var("c"))
                                                                }),
                                                                builder.apps(
                                                                    strec0,
                                                                    &[
                                                                        builder.lam("_", st, |_| st),
                                                                        builder.lam("t", bl, |builder| {
                                                                            builder.lam("c", ct, |builder| {
                                                                                builder.app2(
                                                                                    strip_mk,
                                                                                    builder.app1(
                                                                                        bctor,
                                                                                        builder.var("t"),
                                                                                    ),
                                                                                    builder.app1(
                                                                                        count_s,
                                                                                        builder.var("c"),
                                                                                    ),
                                                                                )
                                                                            })
                                                                        }),
                                                                        st_,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let rhs = builder.app1(
                                                            count_s,
                                                            builder.apps(
                                                                strec0,
                                                                &[
                                                                    builder.lam("_", st, |_| ct),
                                                                    builder.lam("_t", bl, |builder| {
                                                                        builder.lam("c", ct, |builder| {
                                                                            builder.var("c")
                                                                        })
                                                                    }),
                                                                    st_,
                                                                ],
                                                            ),
                                                        );
                                                        builder.id(ct, lhs, rhs)
                                                    });
                                                    builder.apps(
                                                        strec0,
                                                        &[
                                                            mst,
                                                            builder.lam("_t", bl, |builder| {
                                                                builder.lam("c", ct, |builder| {
                                                                    builder.refl(
                                                                        ct,
                                                                        builder.app1(count_s, builder.var("c")),
                                                                    )
                                                                })
                                                            }),
                                                            builder.app1(strip_msb, prefix_term),
                                                        ],
                                                    )
                                                };
                                                let p2 = builder.transport(
                                                    ct,
                                                    builder.lam("w", ct, |builder| {
                                                        builder.id(
                                                            two,
                                                            builder.app2(
                                                                count_lt,
                                                                builder.var("w"),
                                                                builder.app1(count_s, builder.var("k")),
                                                            ),
                                                            builder.two_one(),
                                                        )
                                                    }),
                                                    builder.app1(count_s, builder.app1(strip_len, prefix_term)),
                                                    builder.app1(strip_len, builder.app1(pctor, prefix_term)),
                                                    builder.sym(
                                                        ct,
                                                        builder.app1(strip_len, builder.app1(pctor, prefix_term)),
                                                        builder.app1(count_s, builder.app1(strip_len, prefix_term)),
                                                        sl_eq,
                                                    ),
                                                    builder.snd(head_term),
                                                );
                                                let out_ty = builder.sigma(
                                                    "_1",
                                                    builder.id(pos_type, builder.app1(pctor, prefix_term), builder.app1(pctor, rest_term)),
                                                    |builder| {
                                                        builder.id(
                                                            two,
                                                            builder.app2(
                                                                count_lt,
                                                                builder.app1(
                                                                    strip_len,
                                                                    builder.app1(pctor, builder.shift(prefix_term, 0, 1)),
                                                                ),
                                                                builder.app1(count_s, builder.shift(remaining_count, 0, 1)),
                                                            ),
                                                            builder.two_one(),
                                                        )
                                                    },
                                                );
                                                builder.ascribe(out_ty, builder.pair(p1, p2))
                                            })
                                        });
                                        let br_f = builder.lam("hi", pos_type, |builder| {
                                            builder.lam("lo", bl, |builder| {
                                                let high_term = builder.var("hi");
                                                let low_term = builder.var("lo");
                                                let remaining_count = builder.var("k");
                                                let rest_term = builder.var("r");
                                                let in_ty = builder.sigma(
                                                    "_1",
                                                    builder.id(ct, builder.app1(bitlist_len, low_term), remaining_count),
                                                    |builder| {
                                                        builder.id(
                                                            pos_type,
                                                            builder.app2(
                                                                prepend_bits,
                                                                builder.shift(low_term, 0, 1),
                                                                builder.shift(high_term, 0, 1),
                                                            ),
                                                            builder.shift(rest_term, 0, 1),
                                                        )
                                                    },
                                                );
                                                builder.lam("h", in_ty, |builder| {
                                                    let high_term = builder.var("hi");
                                                    let low_term = builder.var("lo");
                                                    let remaining_count = builder.var("k");
                                                    let rest_term = builder.var("r");
                                                    let head_term = builder.var("h");
                                                    let fc = builder.lam("_z", ct, |builder| {
                                                        builder.app1(count_s, builder.var("_z"))
                                                    });
                                                    let p1 = builder.cong(
                                                        ct,
                                                        ct,
                                                        fc,
                                                        builder.app1(bitlist_len, low_term),
                                                        remaining_count,
                                                        builder.fst(head_term),
                                                    );
                                                    let fp = builder.lam("_z", pos_type, |builder| {
                                                        builder.app1(pctor, builder.var("_z"))
                                                    });
                                                    let p2 = builder.cong(
                                                        pos_type,
                                                        pos_type,
                                                        fp,
                                                        builder.app2(prepend_bits, low_term, high_term),
                                                        rest_term,
                                                        builder.snd(head_term),
                                                    );
                                                    let out_ty = builder.sigma(
                                                        "_1",
                                                        builder.id(
                                                            ct,
                                                            builder.app1(
                                                                count_s,
                                                                builder.app1(bitlist_len, low_term),
                                                            ),
                                                            builder.app1(count_s, remaining_count),
                                                        ),
                                                        |builder| {
                                                            builder.id(
                                                                pos_type,
                                                                builder.app1(
                                                                    pctor,
                                                                    builder.app2(
                                                                        prepend_bits,
                                                                        builder.shift(low_term, 0, 1),
                                                                        builder.shift(high_term, 0, 1),
                                                                    ),
                                                                ),
                                                                builder.app1(pctor, builder.shift(rest_term, 0, 1)),
                                                            )
                                                        },
                                                    );
                                                    builder.ascribe(out_ty, builder.pair(p1, p2))
                                                })
                                            })
                                        });
                                        builder.apps(
                                            builder.apps(
                                                srec0,
                                                &[ms, br_s, br_f, builder.app2(split_bits, remaining_count, rest_term)],
                                            ),
                                            &[builder.apps(builder.var("ih"), &[rest_term])],
                                        )
                                    })
                                })
                            };
                            builder.apps(prec, &[mp, p1, step(builder, false), step(builder, true), builder.var("x")])
                        })
                    })
                });
                builder.apps(crec, &[mc, cz, cs, builder.var("n")])
            })
        },
    )?;

    // (i) `bitlist_to_bin_pad_to_bits` :
    //     For `e7` with `strip_len e7 < 7`, `bitlist_to_bin (pad_to_bits 7 e7) = BPos e7`!
    //     Proved by a 10-line induction on `n`:
    //     `Π(n : Count) (q : BinPos). count_lt (strip_len q) n = One -> Id BinInt (bitlist_to_bin (pad_to_bits n q)) (BPos q)`
    let bitlist_to_bin_zeros = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let bi = builder.c0(bin.bin_int);
            builder.pi("n", ct, |builder| {
                builder.id(
                    bi,
                    builder.app1(
                        bitlist_to_bin,
                        builder.app1(bitlist_zeros, builder.var("n")),
                    ),
                    builder.c0(bin.bin_zero),
                )
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let bi = builder.c0(bin.bin_int);
            let crec = builder.c_level(count_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.id(
                        bi,
                        builder.app1(
                            bitlist_to_bin,
                            builder.app1(bitlist_zeros, builder.var("n_")),
                        ),
                        builder.c0(bin.bin_zero),
                    )
                });
                let cz = builder.refl(bi, builder.c0(bin.bin_zero));
                let cs = builder.lam("j", ct, |builder| {
                    let inner_count = builder.var("j");
                    let ih_ty = builder.id(
                        bi,
                        builder.app1(bitlist_to_bin, builder.app1(bitlist_zeros, inner_count)),
                        builder.c0(bin.bin_zero),
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let inner_count = builder.var("j");
                        let step_fn = builder.lam("_z", bi, |builder| {
                            builder.app1(arith.bin_double, builder.var("_z"))
                        });
                        builder.cong(
                            bi,
                            bi,
                            step_fn,
                            builder.app1(bitlist_to_bin, builder.app1(bitlist_zeros, inner_count)),
                            builder.c0(bin.bin_zero),
                            builder.var("ih"),
                        )
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    let zeros_len = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            builder.pi("n", ct, |builder| {
                builder.id(
                    ct,
                    builder.app1(bitlist_len, builder.app1(bitlist_zeros, builder.var("n"))),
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
                        builder.app1(bitlist_len, builder.app1(bitlist_zeros, builder.var("n_"))),
                        builder.var("n_"),
                    )
                });
                let cz = builder.refl(ct, builder.c0(count_z));
                let cs = builder.lam("j", ct, |builder| {
                    let inner_count = builder.var("j");
                    let ih_ty = builder.id(
                        ct,
                        builder.app1(bitlist_len, builder.app1(bitlist_zeros, inner_count)),
                        inner_count,
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        let inner_count = builder.var("j");
                        let step_fn = builder
                            .lam("_z", ct, |builder| builder.app1(count_s, builder.var("_z")));
                        builder.cong(
                            ct,
                            ct,
                            step_fn,
                            builder.app1(bitlist_len, builder.app1(bitlist_zeros, inner_count)),
                            inner_count,
                            builder.var("ih"),
                        )
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    #[rustfmt::skip]
    let pad_to_bits_len = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            builder.pi("n", ct, |builder| {
                builder.pi("q", pos_type, |builder| {
                    builder.id(
                        ct,
                        builder.app1(bitlist_len, builder.app2(pad_to_bits, builder.var("n"), builder.var("q"))),
                        builder.var("n"),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let crec = builder.c_level(count_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.pi("q", pos_type, |builder| {
                        builder.id(
                            ct,
                            builder.app1(bitlist_len, builder.app2(pad_to_bits, builder.var("n_"), builder.var("q"))),
                            builder.var("n_"),
                        )
                    })
                });
                let cz = builder.lam("_q", pos_type, |builder| builder.refl(ct, builder.c0(count_z)));
                let cs = builder.lam("k", ct, |builder| {
                    let ih_ty = builder.pi("q", pos_type, |builder| {
                        builder.id(
                            ct,
                            builder.app1(bitlist_len, builder.app2(pad_to_bits, builder.var("k"), builder.var("q"))),
                            builder.var("k"),
                        )
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("q", pos_type, |builder| {
                            let remaining_count = builder.var("k");
                            let mp = builder.lam("q_", pos_type, |builder| {
                                builder.id(
                                    ct,
                                    builder.app1(
                                        bitlist_len,
                                        builder.app2(
                                            pad_to_bits,
                                            builder.app1(count_s, builder.var("k")),
                                            builder.var("q_"),
                                        ),
                                    ),
                                    builder.app1(count_s, builder.var("k")),
                                )
                            });
                            let fc = builder.lam("_z", ct, |builder| builder.app1(count_s, builder.var("_z")));
                            let p1 = builder.cong(
                                ct,
                                ct,
                                fc,
                                builder.app1(bitlist_len, builder.app1(bitlist_zeros, remaining_count)),
                                remaining_count,
                                builder.app1(zeros_len, remaining_count),
                            );
                            let step = |builder: &Builder<'_>| {
                                builder.lam("r", pos_type, |builder| {
                                    let rest_term = builder.var("r");
                                    let _ihp_ty = builder.id(
                                        ct,
                                        builder.app1(
                                            bitlist_len,
                                            builder.app2(pad_to_bits, builder.app1(count_s, builder.var("k")), rest_term),
                                        ),
                                        builder.app1(count_s, builder.var("k")),
                                    );
                                    builder.lam("_ihp", _ihp_ty, |builder| {
                                        let rest_term = builder.var("r");
                                        let remaining_count = builder.var("k");
                                        let fc = builder.lam("_z", ct, |builder| builder.app1(count_s, builder.var("_z")));
                                        builder.cong(
                                            ct,
                                            ct,
                                            fc,
                                            builder.app1(bitlist_len, builder.app2(pad_to_bits, remaining_count, rest_term)),
                                            remaining_count,
                                            builder.apps(builder.var("ih"), &[rest_term]),
                                        )
                                    })
                                })
                            };
                            builder.apps(prec, &[mp, p1, step(builder), step(builder), builder.var("q")])
                        })
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    #[rustfmt::skip]
    let bitlist_to_bin_pad = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let two = builder.two();
            builder.pi("n", ct, |builder| {
                builder.pi("q", pos_type, |builder| {
                    let count_arg = builder.var("n");
                    let prefix_term = builder.var("q");
                    builder.arrow(
                        builder.id(two, builder.app2(count_lt, builder.app1(strip_len, prefix_term), count_arg), builder.two_one()),
                        builder.id(
                            bi,
                            builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, count_arg, prefix_term)),
                            builder.app1(bin.bin_pos_ctor, prefix_term),
                        ),
                    )
                })
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let pos_type = builder.c0(bin.bin_pos);
            let bi = builder.c0(bin.bin_int);
            let bl = builder.c0(bit_list);
            let st = builder.c0(strip_ty);
            let two = builder.two();
            let crec = builder.c_level(count_rec, 0);
            let prec = builder.c_level(bin.pos_rec, 0);
            let strec0 = builder.c_level(strip_rec, 0);
            let two_disc_local = |builder: &Builder<'_>, goal: TermHandle, eq: TermHandle| {
                let zero_bit = builder.two_zero();
                let one_bit = builder.two_one();
                let motive = builder.lam("_d_w", two, |builder| {
                    let witness_term = builder.var("_d_w");
                    builder.lam("_d_p", builder.id(two, zero_bit, witness_term), |builder| {
                        let witness_term = builder.var("_d_w");
                        let goal2 = builder.shift(goal, 0, 2);
                        let dm = builder.lam("_d_b", two, |builder| builder.type_n(0));
                        builder.case_two(dm, builder.id(two, zero_bit, zero_bit), goal2, witness_term)
                    })
                });
                builder.id_elim(motive, builder.refl(two, zero_bit), one_bit, eq)
            };
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.pi("q", pos_type, |builder| {
                        let count_arg = builder.var("n_");
                        let prefix_term = builder.var("q");
                        builder.arrow(
                            builder.id(two, builder.app2(count_lt, builder.app1(strip_len, prefix_term), count_arg), builder.two_one()),
                            builder.id(
                                bi,
                                builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, count_arg, prefix_term)),
                                builder.app1(bin.bin_pos_ctor, prefix_term),
                            ),
                        )
                    })
                });
                let cz = builder.lam("q", pos_type, |builder| {
                    let prefix_term = builder.var("q");
                    // count_lt (strip_len q) CZ = Zero for all q (by case split on strip_len q)
                    let h_ty = builder.id(
                        two,
                        builder.app2(count_lt, builder.app1(strip_len, prefix_term), builder.c0(count_z)),
                        builder.two_one(),
                    );
                    builder.lam("h", h_ty, |builder| {
                        let prefix_term = builder.var("q");
                        let mc = builder.lam("c_", ct, |builder| {
                            let c_ = builder.var("c_");
                            let q1 = builder.shift(prefix_term, 0, 1);
                            builder.arrow(
                                builder.id(two, builder.app2(count_lt, c_, builder.c0(count_z)), builder.two_one()),
                                builder.id(
                                    bi,
                                    builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, builder.c0(count_z), q1)),
                                    builder.app1(bin.bin_pos_ctor, q1),
                                ),
                            )
                        });
                        let br0 = builder.lam("h0", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                            let prefix_term = builder.var("q");
                            two_disc_local(
                                builder,
                                builder.id(bi, builder.c0(bin.bin_zero), builder.app1(bin.bin_pos_ctor, prefix_term)),
                                builder.var("h0"),
                            )
                        });
                        let brs = builder.lam("_j", ct, |builder| {
                            let ih_ty = builder.arrow(
                                builder.id(
                                    two,
                                    builder.app2(count_lt, builder.var("_j"), builder.c0(count_z)),
                                    builder.two_one(),
                                ),
                                builder.id(bi, builder.c0(bin.bin_zero), builder.app1(bin.bin_pos_ctor, builder.var("q"))),
                            );
                            builder.lam("_ihc", ih_ty, |builder| {
                                builder.lam("h0", builder.id(two, builder.two_zero(), builder.two_one()), |builder| {
                                    let prefix_term = builder.var("q");
                                    two_disc_local(
                                        builder,
                                        builder.id(bi, builder.c0(bin.bin_zero), builder.app1(bin.bin_pos_ctor, prefix_term)),
                                        builder.var("h0"),
                                    )
                                })
                            })
                        });
                        builder.apps(
                            builder.apps(crec, &[mc, br0, brs, builder.app1(strip_len, prefix_term)]),
                            &[builder.var("h")],
                        )
                    })
                });
                let cs = builder.lam("k", ct, |builder| {
                    let ih_ty = builder.pi("q", pos_type, |builder| {
                        let remaining_count = builder.var("k");
                        let prefix_term = builder.var("q");
                        builder.arrow(
                            builder.id(two, builder.app2(count_lt, builder.app1(strip_len, prefix_term), remaining_count), builder.two_one()),
                            builder.id(
                                bi,
                                builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, remaining_count, prefix_term)),
                                builder.app1(bin.bin_pos_ctor, prefix_term),
                            ),
                        )
                    });
                    builder.lam("ih", ih_ty, |builder| {
                        builder.lam("q", pos_type, |builder| {
                            let mp = builder.lam("q_", pos_type, |builder| {
                                let sn = builder.app1(count_s, builder.var("k"));
                                let prefix_term = builder.var("q_");
                                builder.arrow(
                                    builder.id(
                                        two,
                                        builder.app2(count_lt, builder.app1(strip_len, prefix_term), sn),
                                        builder.two_one(),
                                    ),
                                    builder.id(
                                        bi,
                                        builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, sn, prefix_term)),
                                        builder.app1(bin.bin_pos_ctor, prefix_term),
                                    ),
                                )
                            });
                            let p1 = builder.lam("_h", builder.id(two, builder.two_one(), builder.two_one()), |builder| {
                                let remaining_count = builder.var("k");
                                let fo = builder.lam("_z", bi, |builder| builder.app1(arith.bin_odd, builder.var("_z")));
                                builder.cong(
                                    bi,
                                    bi,
                                    fo,
                                    builder.app1(bitlist_to_bin, builder.app1(bitlist_zeros, remaining_count)),
                                    builder.c0(bin.bin_zero),
                                    builder.app1(bitlist_to_bin_zeros, remaining_count),
                                )
                            });
                            let step = |builder: &Builder<'_>, bit1: bool| {
                                let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                                let bctor = if bit1 { bit_1 } else { bit_0 };
                                let bop = if bit1 {
                                    arith.bin_odd
                                } else {
                                    arith.bin_double
                                };
                                builder.lam("r", pos_type, |builder| {
                                    let sn = builder.app1(count_s, builder.var("k"));
                                    let rest_term = builder.var("r");
                                    let ihp_ty = builder.arrow(
                                        builder.id(
                                            two,
                                            builder.app2(count_lt, builder.app1(strip_len, rest_term), sn),
                                            builder.two_one(),
                                        ),
                                        builder.id(
                                            bi,
                                            builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, sn, rest_term)),
                                            builder.app1(bin.bin_pos_ctor, rest_term),
                                        ),
                                    );
                                    builder.lam("_ihp", ihp_ty, |builder| {
                                        let rest_term = builder.var("r");
                                        let sn = builder.app1(count_s, builder.var("k"));
                                        let h_ty = builder.id(
                                            two,
                                            builder.app2(
                                                count_lt,
                                                builder.app1(strip_len, builder.app1(pctor, rest_term)),
                                                sn,
                                            ),
                                            builder.two_one(),
                                        );
                                        builder.lam("h", h_ty, |builder| {
                                            let rest_term = builder.var("r");
                                            let remaining_count = builder.var("k");
                                            // Transport h along `strip_len (pctor r) = CS (strip_len r)`
                                            let mst = builder.lam("st_", st, |builder| {
                                                let st_ = builder.var("st_");
                                                let k1 = builder.shift(remaining_count, 0, 1);
                                                let lhs_c = builder.apps(
                                                    strec0,
                                                    &[
                                                        builder.lam("_", st, |_| ct),
                                                        builder.lam("_t", bl, |builder| {
                                                            builder.lam("c", ct, |builder| builder.var("c"))
                                                        }),
                                                        builder.apps(
                                                            strec0,
                                                            &[
                                                                builder.lam("_", st, |_| st),
                                                                builder.lam("t", bl, |builder| {
                                                                    builder.lam("c", ct, |builder| {
                                                                        builder.app2(
                                                                            strip_mk,
                                                                            builder.app1(
                                                                                bctor,
                                                                                builder.var("t"),
                                                                            ),
                                                                            builder.app1(
                                                                                count_s,
                                                                                builder.var("c"),
                                                                            ),
                                                                        )
                                                                    })
                                                                }),
                                                                st_,
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                let rhs_c = builder.apps(
                                                    strec0,
                                                    &[
                                                        builder.lam("_", st, |_| ct),
                                                        builder.lam("_t", bl, |builder| {
                                                            builder.lam("c", ct, |builder| builder.var("c"))
                                                        }),
                                                        st_,
                                                    ],
                                                );
                                                builder.arrow(
                                                    builder.id(
                                                        two,
                                                        builder.app2(
                                                            count_lt,
                                                            lhs_c,
                                                            builder.app1(count_s, k1),
                                                        ),
                                                        builder.two_one(),
                                                    ),
                                                    builder.id(
                                                        two,
                                                        builder.app2(count_lt, rhs_c, k1),
                                                        builder.two_one(),
                                                    ),
                                                )
                                            });
                                            let h_r = builder.apps(
                                                builder.apps(
                                                    strec0,
                                                    &[
                                                        mst,
                                                        builder.lam("_t", bl, |builder| {
                                                            builder.lam("c", ct, |builder| {
                                                                let remaining_count = builder.var("k");
                                                                let count_term = builder.var("c");
                                                                builder.lam(
                                                                    "x",
                                                                    builder.id(
                                                                        two,
                                                                        builder.app2(count_lt, count_term, remaining_count),
                                                                        builder.two_one(),
                                                                    ),
                                                                    |builder| builder.var("x"),
                                                                )
                                                            })
                                                        }),
                                                        builder.app1(strip_msb, rest_term),
                                                    ],
                                                ),
                                                &[builder.var("h")],
                                            );
                                            let eq_r = builder.apps(builder.var("ih"), &[rest_term, h_r]);
                                            let step_fn = builder.lam("_z", bi, |builder| builder.app1(bop, builder.var("_z")));
                                            builder.cong(
                                                bi,
                                                bi,
                                                step_fn,
                                                builder.app1(bitlist_to_bin, builder.app2(pad_to_bits, remaining_count, rest_term)),
                                                builder.app1(bin.bin_pos_ctor, rest_term),
                                                eq_r,
                                            )
                                        })
                                    })
                                })
                            };
                            builder.apps(prec, &[mp, p1, step(builder, false), step(builder, true), builder.var("q")])
                        })
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // (j) `round_up_pos_zeros` :
    //     Π(n : Count) (q : BinPos). Id BinPos (round_up_pos q (bitlist_zeros n)) q
    //     Since `bitlist_rem_info (bitlist_zeros n) = MkRI Zero Zero` for ALL `n`!
    #[rustfmt::skip]
    let rem_info_zeros = push_def(
        arena,
        declarations,
        |builder| {
            let ct = builder.c0(count);
            let ri = builder.c0(rem_info_ty);
            builder.pi("n", ct, |builder| {
                builder.id(
                    ri,
                    builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, builder.var("n"))),
                    builder.app2(ri_mk, builder.two_zero(), builder.two_zero()),
                )
            })
        },
        |builder| {
            let ct = builder.c0(count);
            let ri = builder.c0(rem_info_ty);
            let crec = builder.c_level(count_rec, 0);
            let zz = builder.app2(ri_mk, builder.two_zero(), builder.two_zero());
            builder.lam("n", ct, |builder| {
                let motive = builder.lam("n_", ct, |builder| {
                    builder.id(
                        ri,
                        builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, builder.var("n_"))),
                        zz,
                    )
                });
                let cz = builder.refl(ri, zz);
                let cs = builder.lam("j", ct, |builder| {
                    let ih_ty = builder.id(
                        ri,
                        builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, builder.var("j"))),
                        zz,
                    );
                    builder.lam("ih", ih_ty, |builder| {
                        // Case split on j: CZ => Refl; CS _ => ih!
                        let mj = builder.lam("j_", ct, |builder| {
                            let j_ = builder.var("j_");
                            builder.arrow(
                                builder.id(ri, builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, j_)), zz),
                                builder.id(
                                    ri,
                                    builder.app1(
                                        bitlist_rem_info,
                                        builder.app1(bit_0, builder.app1(bitlist_zeros, j_)),
                                    ),
                                    zz,
                                ),
                            )
                        });
                        let bz = builder.lam("_h", builder.id(ri, zz, zz), |_| builder.refl(ri, zz));
                        let bs = builder.lam("k", ct, |builder| {
                            let remaining_count = builder.var("k");
                            let ih2_ty = builder.arrow(
                                builder.id(ri, builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, remaining_count)), zz),
                                builder.id(
                                    ri,
                                    builder.app1(
                                        bitlist_rem_info,
                                        builder.app1(bit_0, builder.app1(bitlist_zeros, remaining_count)),
                                    ),
                                    zz,
                                ),
                            );
                            builder.lam("_ih2", ih2_ty, |builder| {
                                let sk = builder.app1(count_s, builder.var("k"));
                                builder.lam(
                                    "h",
                                    builder.id(
                                        ri,
                                        builder.app1(bitlist_rem_info, builder.app1(bitlist_zeros, sk)),
                                        zz,
                                    ),
                                    |builder| builder.var("h"),
                                )
                            })
                        });
                        builder.apps(builder.apps(crec, &[mj, bz, bs, builder.var("j")]), &[builder.var("ih")])
                    })
                });
                builder.apps(crec, &[motive, cz, cs, builder.var("n")])
            })
        },
    )?;

    // `narrow_norm` checks overflow only on the round-up branch, so `rem_info_zeros`
    // lets `narrow_roundtrip` discharge normal magnitudes without any `pos_eq` proof.
    Some(BitlistLemmas {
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
    })
}

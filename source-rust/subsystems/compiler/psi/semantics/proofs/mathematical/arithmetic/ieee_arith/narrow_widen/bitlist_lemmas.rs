use super::*;

#[allow(dead_code)]
pub(super) struct BitlistLemmas {
    pub(super) bitlist_len: u32,
    pub(super) bitlist_append: u32,
    pub(super) split_bits_prepend_exact: u32,
    pub(super) bitlist_zeros: u32,
    pub(super) count_add: u32,
    pub(super) split_bits_prepend_zeros_full: u32,
    pub(super) prepend_bits_zeros_append: u32,
    pub(super) split_bitlist_zeros: u32,
    pub(super) strip_msb_spec: u32,
    pub(super) count_lt: u32,
    pub(super) strip_len: u32,
    pub(super) split_bits_spec: u32,
    pub(super) bitlist_to_bin_zeros: u32,
    pub(super) zeros_len: u32,
    pub(super) pad_to_bits_len: u32,
    pub(super) bitlist_to_bin_pad: u32,
    pub(super) rem_info_zeros: u32,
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
        |b| b.arrow(b.c0(bit_list), b.c0(count)),
        |b| {
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("l", bl, |b| {
                let m = b.lam("_", bl, |_| ct);
                let step = |b: &Builder<'_>| {
                    b.lam("_t", bl, |b| {
                        b.lam("ih", ct, |b| b.app1(count_s, b.var("ih")))
                    })
                };
                b.apps(rec, &[m, b.c0(count_z), step(b), step(b), b.var("l")])
            })
        },
    )?;

    // (b) `bitlist_append : BitList -> BitList -> BitList`
    let bitlist_append = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bit_list), b.arrow(b.c0(bit_list), b.c0(bit_list))),
        |b| {
            let bl = b.c0(bit_list);
            let rec = b.c_level(bit_list_rec, 0);
            b.lam("a", bl, |b| {
                b.lam("y", bl, |b| {
                    let m = b.lam("_", bl, |_| bl);
                    let c0 = b.lam("_t", bl, |b| {
                        b.lam("ih", bl, |b| b.app1(bit_0, b.var("ih")))
                    });
                    let c1 = b.lam("_t", bl, |b| {
                        b.lam("ih", bl, |b| b.app1(bit_1, b.var("ih")))
                    });
                    b.apps(rec, &[m, b.var("y"), c0, c1, b.var("a")])
                })
            })
        },
    )?;

    // (c) `split_bits_prepend_exact` :
    //     Π(lo : BitList) (hi : BinPos). Id SplitBits (split_bits (bitlist_len lo) (prepend_bits lo hi)) (SFull hi lo)
    let split_bits_prepend_exact = push_def(
        arena,
        declarations,
        |b| {
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            b.pi("lo", bl, |b| {
                b.pi("hi", p, |b| {
                    let lo = b.var("lo");
                    let hi = b.var("hi");
                    b.id(
                        sb,
                        b.app2(
                            split_bits,
                            b.app1(bitlist_len, lo),
                            b.app2(prepend_bits, lo, hi),
                        ),
                        b.app2(split_full, hi, lo),
                    )
                })
            })
        },
        |b| {
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let sb = b.c0(split_bits_ty);
            let brec = b.c_level(bit_list_rec, 0);
            let srec = b.c_level(split_bits_rec, 0);
            b.lam("lo", bl, |b| {
                let m = b.lam("lo_", bl, |b| {
                    b.pi("hi", p, |b| {
                        let lo = b.var("lo_");
                        let hi = b.var("hi");
                        b.id(
                            sb,
                            b.app2(
                                split_bits,
                                b.app1(bitlist_len, lo),
                                b.app2(prepend_bits, lo, hi),
                            ),
                            b.app2(split_full, hi, lo),
                        )
                    })
                });
                let cnil = b.lam("hi", p, |b| {
                    b.refl(sb, b.app2(split_full, b.var("hi"), b.c0(bit_nil)))
                });
                let step = |b: &Builder<'_>, bit1: bool| {
                    let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                    let bctor = if bit1 { bit_1 } else { bit_0 };
                    b.lam("t", bl, |b| {
                        let ih_ty = b.pi("hi", p, |b| {
                            let t = b.var("t");
                            let hi = b.var("hi");
                            b.id(
                                sb,
                                b.app2(
                                    split_bits,
                                    b.app1(bitlist_len, t),
                                    b.app2(prepend_bits, t, hi),
                                ),
                                b.app2(split_full, hi, t),
                            )
                        });
                        b.lam("ih", ih_ty, |b| {
                            b.lam("hi", p, |b| {
                                let t = b.var("t");
                                let hi = b.var("hi");
                                let inner = b.app2(
                                    split_bits,
                                    b.app1(bitlist_len, t),
                                    b.app2(prepend_bits, t, hi),
                                );
                                let f = b.lam("s", sb, |b| {
                                    let ms = b.lam("_", sb, |_| sb);
                                    b.apps(
                                        srec,
                                        &[
                                            ms,
                                            b.lam("q", p, |b| {
                                                b.app1(split_small, b.app1(pctor, b.var("q")))
                                            }),
                                            b.lam("h", p, |b| {
                                                b.lam("l", bl, |b| {
                                                    b.app2(
                                                        split_full,
                                                        b.var("h"),
                                                        b.app1(bctor, b.var("l")),
                                                    )
                                                })
                                            }),
                                            b.var("s"),
                                        ],
                                    )
                                });
                                b.cong(
                                    sb,
                                    sb,
                                    f,
                                    inner,
                                    b.app2(split_full, hi, t),
                                    b.apps(b.var("ih"), &[hi]),
                                )
                            })
                        })
                    })
                };
                b.apps(brec, &[m, cnil, step(b, false), step(b, true), b.var("lo")])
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
        |b| b.arrow(b.c0(count), b.c0(bit_list)),
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let crec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("_", ct, |_| bl);
                b.apps(
                    crec,
                    &[
                        m,
                        b.c0(bit_nil),
                        b.lam("_k", ct, |b| {
                            b.lam("ih", bl, |b| b.app1(bit_0, b.var("ih")))
                        }),
                        b.var("n"),
                    ],
                )
            })
        },
    )?;

    let count_add = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(count), b.c0(count))),
        |b| {
            let ct = b.c0(count);
            let crec = b.c_level(count_rec, 0);
            b.lam("a", ct, |b| {
                b.lam("y", ct, |b| {
                    let m = b.lam("_", ct, |_| ct);
                    b.apps(
                        crec,
                        &[
                            m,
                            b.var("y"),
                            b.lam("_k", ct, |b| {
                                b.lam("ih", ct, |b| b.app1(count_s, b.var("ih")))
                            }),
                            b.var("a"),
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
    let split_bits_prepend_zeros_full = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            b.pi("n", ct, |b| {
                b.pi("k", ct, |b| {
                    b.pi("x", p, |b| {
                        b.pi("hi", p, |b| {
                            b.pi("lo", bl, |b| {
                                let n = b.var("n");
                                let k = b.var("k");
                                let x = b.var("x");
                                let hi = b.var("hi");
                                let lo = b.var("lo");
                                b.arrow(
                                    b.id(sb, b.app2(split_bits, k, x), b.app2(split_full, hi, lo)),
                                    b.id(
                                        sb,
                                        b.app2(
                                            split_bits,
                                            b.app2(count_add, n, k),
                                            b.app2(prepend_zeros, n, x),
                                        ),
                                        b.app2(
                                            split_full,
                                            hi,
                                            b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                                        ),
                                    ),
                                )
                            })
                        })
                    })
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            let crec = b.c_level(count_rec, 0);
            let srec = b.c_level(split_bits_rec, 0);
            let tail = |b: &Builder<'_>, n: TermHandle| {
                b.pi("k", ct, |b| {
                    b.pi("x", p, |b| {
                        b.pi("hi", p, |b| {
                            b.pi("lo", bl, |b| {
                                let n = b.shift(n, 0, 4);
                                let k = b.var("k");
                                let x = b.var("x");
                                let hi = b.var("hi");
                                let lo = b.var("lo");
                                b.arrow(
                                    b.id(sb, b.app2(split_bits, k, x), b.app2(split_full, hi, lo)),
                                    b.id(
                                        sb,
                                        b.app2(
                                            split_bits,
                                            b.app2(count_add, n, k),
                                            b.app2(prepend_zeros, n, x),
                                        ),
                                        b.app2(
                                            split_full,
                                            hi,
                                            b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                                        ),
                                    ),
                                )
                            })
                        })
                    })
                })
            };
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| tail(b, b.var("n_")));
                let cz = b.lam("k", ct, |b| {
                    b.lam("x", p, |b| {
                        b.lam("hi", p, |b| {
                            b.lam("lo", bl, |b| {
                                let h_ty = b.id(
                                    sb,
                                    b.app2(split_bits, b.var("k"), b.var("x")),
                                    b.app2(split_full, b.var("hi"), b.var("lo")),
                                );
                                b.lam("h", h_ty, |b| b.var("h"))
                            })
                        })
                    })
                });
                let cs = b.lam("j", ct, |b| {
                    let ih_ty = tail(b, b.var("j"));
                    b.lam("ih", ih_ty, |b| {
                        b.lam("k", ct, |b| {
                            b.lam("x", p, |b| {
                                b.lam("hi", p, |b| {
                                    b.lam("lo", bl, |b| {
                                        let h_ty = b.id(
                                            sb,
                                            b.app2(split_bits, b.var("k"), b.var("x")),
                                            b.app2(split_full, b.var("hi"), b.var("lo")),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let j = b.var("j");
                                            let k = b.var("k");
                                            let x = b.var("x");
                                            let hi = b.var("hi");
                                            let lo = b.var("lo");
                                            let inner_eq =
                                                b.apps(b.var("ih"), &[k, x, hi, lo, b.var("h")]);
                                            let inner_l = b.app2(
                                                split_bits,
                                                b.app2(count_add, j, k),
                                                b.app2(prepend_zeros, j, x),
                                            );
                                            let inner_r = b.app2(
                                                split_full,
                                                hi,
                                                b.app2(
                                                    bitlist_append,
                                                    b.app1(bitlist_zeros, j),
                                                    lo,
                                                ),
                                            );
                                            let f = b.lam("s", sb, |b| {
                                                let ms = b.lam("_", sb, |_| sb);
                                                b.apps(
                                                    srec,
                                                    &[
                                                        ms,
                                                        b.lam("q", p, |b| {
                                                            b.app1(
                                                                split_small,
                                                                b.app1(bin.pos_x0, b.var("q")),
                                                            )
                                                        }),
                                                        b.lam("h_", p, |b| {
                                                            b.lam("l_", bl, |b| {
                                                                b.app2(
                                                                    split_full,
                                                                    b.var("h_"),
                                                                    b.app1(bit_0, b.var("l_")),
                                                                )
                                                            })
                                                        }),
                                                        b.var("s"),
                                                    ],
                                                )
                                            });
                                            b.cong(sb, sb, f, inner_l, inner_r, inner_eq)
                                        })
                                    })
                                })
                            })
                        })
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // (e) `prepend_bits_append` :
    //     Π(a b : BitList) (hi : BinPos).
    //       Id BinPos (prepend_bits (bitlist_append a b) hi) (prepend_bits a (prepend_bits b hi))
    //     Wait: for `bitlist_zeros n`: `prepend_bits (bitlist_append (bitlist_zeros n) lo) hi = prepend_zeros n (prepend_bits lo hi)`!
    let prepend_bits_zeros_append = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            b.pi("n", ct, |b| {
                b.pi("lo", bl, |b| {
                    b.pi("hi", p, |b| {
                        let n = b.var("n");
                        let lo = b.var("lo");
                        let hi = b.var("hi");
                        b.id(
                            p,
                            b.app2(
                                prepend_bits,
                                b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                                hi,
                            ),
                            b.app2(prepend_zeros, n, b.app2(prepend_bits, lo, hi)),
                        )
                    })
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let p = b.c0(bin.bin_pos);
            let crec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.pi("lo", bl, |b| {
                        b.pi("hi", p, |b| {
                            let n = b.var("n_");
                            let lo = b.var("lo");
                            let hi = b.var("hi");
                            b.id(
                                p,
                                b.app2(
                                    prepend_bits,
                                    b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                                    hi,
                                ),
                                b.app2(prepend_zeros, n, b.app2(prepend_bits, lo, hi)),
                            )
                        })
                    })
                });
                let cz = b.lam("lo", bl, |b| {
                    b.lam("hi", p, |b| {
                        b.refl(p, b.app2(prepend_bits, b.var("lo"), b.var("hi")))
                    })
                });
                let cs = b.lam("j", ct, |b| {
                    let ih_ty = b.pi("lo", bl, |b| {
                        b.pi("hi", p, |b| {
                            let j = b.var("j");
                            let lo = b.var("lo");
                            let hi = b.var("hi");
                            b.id(
                                p,
                                b.app2(
                                    prepend_bits,
                                    b.app2(bitlist_append, b.app1(bitlist_zeros, j), lo),
                                    hi,
                                ),
                                b.app2(prepend_zeros, j, b.app2(prepend_bits, lo, hi)),
                            )
                        })
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("lo", bl, |b| {
                            b.lam("hi", p, |b| {
                                let j = b.var("j");
                                let lo = b.var("lo");
                                let hi = b.var("hi");
                                let f = b.lam("_z", p, |b| b.app1(bin.pos_x0, b.var("_z")));
                                b.cong(
                                    p,
                                    p,
                                    f,
                                    b.app2(
                                        prepend_bits,
                                        b.app2(bitlist_append, b.app1(bitlist_zeros, j), lo),
                                        hi,
                                    ),
                                    b.app2(prepend_zeros, j, b.app2(prepend_bits, lo, hi)),
                                    b.apps(b.var("ih"), &[lo, hi]),
                                )
                            })
                        })
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // (f) `split_bitlist_zeros` :
    //     Π(n : Count) (lo : BitList).
    //       Id SplitList (split_bitlist n (bitlist_append (bitlist_zeros n) lo)) (MkSL (bitlist_zeros n) lo)
    let split_bitlist_zeros = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let sl = b.c0(sl_ty);
            b.pi("n", ct, |b| {
                b.pi("lo", bl, |b| {
                    let n = b.var("n");
                    let lo = b.var("lo");
                    b.id(
                        sl,
                        b.app2(
                            split_bitlist,
                            n,
                            b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                        ),
                        b.app2(sl_mk, b.app1(bitlist_zeros, n), lo),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let sl = b.c0(sl_ty);
            let crec = b.c_level(count_rec, 0);
            let srec = b.c_level(sl_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.pi("lo", bl, |b| {
                        let n = b.var("n_");
                        let lo = b.var("lo");
                        b.id(
                            sl,
                            b.app2(
                                split_bitlist,
                                n,
                                b.app2(bitlist_append, b.app1(bitlist_zeros, n), lo),
                            ),
                            b.app2(sl_mk, b.app1(bitlist_zeros, n), lo),
                        )
                    })
                });
                let cz = b.lam("lo", bl, |b| {
                    b.refl(sl, b.app2(sl_mk, b.c0(bit_nil), b.var("lo")))
                });
                let cs = b.lam("j", ct, |b| {
                    let ih_ty = b.pi("lo", bl, |b| {
                        let j = b.var("j");
                        let lo = b.var("lo");
                        b.id(
                            sl,
                            b.app2(
                                split_bitlist,
                                j,
                                b.app2(bitlist_append, b.app1(bitlist_zeros, j), lo),
                            ),
                            b.app2(sl_mk, b.app1(bitlist_zeros, j), lo),
                        )
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("lo", bl, |b| {
                            let j = b.var("j");
                            let lo = b.var("lo");
                            let f = b.lam("s", sl, |b| {
                                let ms = b.lam("_", sl, |_| sl);
                                b.apps(
                                    srec,
                                    &[
                                        ms,
                                        b.lam("l", bl, |b| {
                                            b.lam("h", bl, |b| {
                                                b.app2(sl_mk, b.app1(bit_0, b.var("l")), b.var("h"))
                                            })
                                        }),
                                        b.var("s"),
                                    ],
                                )
                            });
                            b.cong(
                                sl,
                                sl,
                                f,
                                b.app2(
                                    split_bitlist,
                                    j,
                                    b.app2(bitlist_append, b.app1(bitlist_zeros, j), lo),
                                ),
                                b.app2(sl_mk, b.app1(bitlist_zeros, j), lo),
                                b.apps(b.var("ih"), &[lo]),
                            )
                        })
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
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
    let strip_msb_spec = push_def(
        arena,
        declarations,
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let st = b.c0(strip_ty);
            let srec = b.c_level(strip_rec, 1);
            b.pi("q", p, |b| {
                let q = b.var("q");
                let ms = b.lam("_", st, |b| b.type_n(0));
                let br = b.lam("t", bl, |b| {
                    b.lam("c", ct, |b| {
                        let t = b.var("t");
                        let c = b.var("c");
                        let q2 = b.shift(q, 0, 2);
                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, t), c), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(t, 0, 1), b.c0(bin.pos_one)),
                                b.shift(q2, 0, 1),
                            )
                        })
                    })
                });
                b.apps(srec, &[ms, br, b.app1(strip_msb, q)])
            })
        },
        |b| {
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let ct = b.c0(count);
            let st = b.c0(strip_ty);
            let prec = b.c_level(bin.pos_rec, 0);
            let srec0 = b.c_level(strip_rec, 0);
            let srec1 = b.c_level(strip_rec, 1);
            let spec_ty = |b: &Builder<'_>, q: TermHandle| {
                let ms = b.lam("_", st, |b| b.type_n(0));
                let br = b.lam("t", bl, |b| {
                    b.lam("c", ct, |b| {
                        let t = b.var("t");
                        let c = b.var("c");
                        let q2 = b.shift(q, 0, 2);
                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, t), c), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(t, 0, 1), b.c0(bin.pos_one)),
                                b.shift(q2, 0, 1),
                            )
                        })
                    })
                });
                b.apps(srec1, &[ms, br, b.app1(strip_msb, q)])
            };
            b.lam("q", p, |b| {
                let mp = b.lam("q_", p, |b| spec_ty(b, b.var("q_")));
                let c1 = b.ascribe(
                    spec_ty(b, b.c0(bin.pos_one)),
                    b.pair(b.refl(ct, b.c0(count_z)), b.refl(p, b.c0(bin.pos_one))),
                );
                let step = |b: &Builder<'_>, bit1: bool| {
                    let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                    let bctor = if bit1 { bit_1 } else { bit_0 };
                    b.lam("r", p, |b| {
                        let ih_ty = spec_ty(b, b.var("r"));
                        b.lam("ih", ih_ty, |b| {
                            let r = b.var("r");
                            // Eliminate `strip_msb r`!
                            let ms = b.lam("s_", st, |b| {
                                let r1 = b.shift(r, 0, 1);
                                let s_ = b.var("s_");
                                let in_spec = {
                                    let m1 = b.lam("_", st, |b| b.type_n(0));
                                    let br1 = b.lam("t", bl, |b| {
                                        b.lam("c", ct, |b| {
                                            let t = b.var("t");
                                            let c = b.var("c");
                                            let r3 = b.shift(r1, 0, 2);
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
                                                        b.shift(r3, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    b.apps(srec1, &[m1, br1, s_])
                                };
                                let out_s = {
                                    let m0 = b.lam("_", st, |_| st);
                                    let br0 = b.lam("t", bl, |b| {
                                        b.lam("c", ct, |b| {
                                            b.app2(
                                                strip_mk,
                                                b.app1(bctor, b.var("t")),
                                                b.app1(count_s, b.var("c")),
                                            )
                                        })
                                    });
                                    b.apps(srec0, &[m0, br0, s_])
                                };
                                let out_spec = {
                                    let m1 = b.lam("_", st, |b| b.type_n(0));
                                    let br1 = b.lam("t", bl, |b| {
                                        b.lam("c", ct, |b| {
                                            let t = b.var("t");
                                            let c = b.var("c");
                                            let xr = b.app1(pctor, b.shift(r1, 0, 2));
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
                                                        b.shift(xr, 0, 1),
                                                    )
                                                },
                                            )
                                        })
                                    });
                                    b.apps(srec1, &[m1, br1, out_s])
                                };
                                b.arrow(in_spec, out_spec)
                            });
                            let br = b.lam("t", bl, |b| {
                                b.lam("c", ct, |b| {
                                    let t = b.var("t");
                                    let c = b.var("c");
                                    let r = b.var("r");
                                    let in_ty =
                                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, t), c), |b| {
                                            b.id(
                                                p,
                                                b.app2(
                                                    prepend_bits,
                                                    b.shift(t, 0, 1),
                                                    b.c0(bin.pos_one),
                                                ),
                                                b.shift(r, 0, 1),
                                            )
                                        });
                                    b.lam("h", in_ty, |b| {
                                        let t = b.var("t");
                                        let c = b.var("c");
                                        let r = b.var("r");
                                        let h = b.var("h");
                                        let fc = b.lam("_z", ct, |b| b.app1(count_s, b.var("_z")));
                                        let p1 =
                                            b.cong(ct, ct, fc, b.app1(bitlist_len, t), c, b.fst(h));
                                        let fp = b.lam("_z", p, |b| b.app1(pctor, b.var("_z")));
                                        let p2 = b.cong(
                                            p,
                                            p,
                                            fp,
                                            b.app2(prepend_bits, t, b.c0(bin.pos_one)),
                                            r,
                                            b.snd(h),
                                        );
                                        let out_ty = b.sigma(
                                            "_1",
                                            b.id(
                                                ct,
                                                b.app1(count_s, b.app1(bitlist_len, t)),
                                                b.app1(count_s, c),
                                            ),
                                            |b| {
                                                b.id(
                                                    p,
                                                    b.app1(
                                                        pctor,
                                                        b.app2(
                                                            prepend_bits,
                                                            b.shift(t, 0, 1),
                                                            b.c0(bin.pos_one),
                                                        ),
                                                    ),
                                                    b.app1(pctor, b.shift(r, 0, 1)),
                                                )
                                            },
                                        );
                                        b.ascribe(out_ty, b.pair(p1, p2))
                                    })
                                })
                            });
                            b.apps(
                                b.apps(srec0, &[ms, br, b.app1(strip_msb, r)]),
                                &[b.var("ih")],
                            )
                        })
                    })
                };
                b.apps(prec, &[mp, c1, step(b, false), step(b, true), b.var("q")])
            })
        },
    )?;

    // (h) `count_lt : Count -> Count -> Two` + `split_bits_spec`:
    //     For `split_bits n x`:
    //     - `SSmall q` => `(Id BinPos q x) × (count_lt (strip_len q) n = One)`
    //     - `SFull hi lo` => `(Id Count (bitlist_len lo) n) × (Id BinPos (prepend_bits lo hi) x)`
    let count_lt = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(count), b.arrow(b.c0(count), b.two())),
        |b| {
            let ct = b.c0(count);
            let two = b.two();
            let crec = b.c_level(count_rec, 0);
            let ma = b.lam("_", ct, |_| b.arrow(ct, two));
            let mb = b.lam("_", ct, |_| two);
            let cz = b.lam("y", ct, |b| {
                b.apps(
                    crec,
                    &[
                        mb,
                        b.two_zero(),
                        b.lam("_j", ct, |b| b.lam("_ih", two, |b| b.two_one())),
                        b.var("y"),
                    ],
                )
            });
            let cs = b.lam("_i", ct, |b| {
                b.lam("ih", b.arrow(ct, two), |b| {
                    b.lam("y", ct, |b| {
                        b.apps(
                            crec,
                            &[
                                mb,
                                b.two_zero(),
                                b.lam("j", ct, |b| {
                                    b.lam("_ihy", two, |b| b.apps(b.var("ih"), &[b.var("j")]))
                                }),
                                b.var("y"),
                            ],
                        )
                    })
                })
            });
            b.lam("x", ct, |b| b.apps(crec, &[ma, cz, cs, b.var("x")]))
        },
    )?;

    let strip_len = push_def(
        arena,
        declarations,
        |b| b.arrow(b.c0(bin.bin_pos), b.c0(count)),
        |b| {
            let p = b.c0(bin.bin_pos);
            let ct = b.c0(count);
            let bl = b.c0(bit_list);
            let st = b.c0(strip_ty);
            let srec = b.c_level(strip_rec, 0);
            b.lam("q", p, |b| {
                let m = b.lam("_", st, |_| ct);
                let br = b.lam("_t", bl, |b| b.lam("c", ct, |b| b.var("c")));
                b.apps(srec, &[m, br, b.app1(strip_msb, b.var("q"))])
            })
        },
    )?;

    let split_bits_spec = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            let two = b.two();
            let srec1 = b.c_level(split_bits_rec, 1);
            b.pi("n", ct, |b| {
                b.pi("x", p, |b| {
                    let n = b.var("n");
                    let x = b.var("x");
                    let ms = b.lam("_", sb, |b| b.type_n(0));
                    let br_s = b.lam("q", p, |b| {
                        let q = b.var("q");
                        let n1 = b.shift(n, 0, 1);
                        let x1 = b.shift(x, 0, 1);
                        b.sigma("_1", b.id(p, q, x1), |b| {
                            b.id(
                                two,
                                b.app2(
                                    count_lt,
                                    b.app1(strip_len, b.shift(q, 0, 1)),
                                    b.shift(n1, 0, 1),
                                ),
                                b.two_one(),
                            )
                        })
                    });
                    let br_f = b.lam("hi", p, |b| {
                        b.lam("lo", bl, |b| {
                            let hi = b.var("hi");
                            let lo = b.var("lo");
                            let n2 = b.shift(n, 0, 2);
                            let x2 = b.shift(x, 0, 2);
                            b.sigma("_1", b.id(ct, b.app1(bitlist_len, lo), n2), |b| {
                                b.id(
                                    p,
                                    b.app2(prepend_bits, b.shift(lo, 0, 1), b.shift(hi, 0, 1)),
                                    b.shift(x2, 0, 1),
                                )
                            })
                        })
                    });
                    b.apps(srec1, &[ms, br_s, br_f, b.app2(split_bits, n, x)])
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bl = b.c0(bit_list);
            let sb = b.c0(split_bits_ty);
            let st = b.c0(strip_ty);
            let two = b.two();
            let crec = b.c_level(count_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let srec0 = b.c_level(split_bits_rec, 0);
            let srec1 = b.c_level(split_bits_rec, 1);
            let strec0 = b.c_level(strip_rec, 0);
            let spec_of = |b: &Builder<'_>, n: TermHandle, x: TermHandle, s: TermHandle| {
                let ms = b.lam("_", sb, |b| b.type_n(0));
                let br_s = b.lam("q", p, |b| {
                    let q = b.var("q");
                    let n1 = b.shift(n, 0, 1);
                    let x1 = b.shift(x, 0, 1);
                    b.sigma("_1", b.id(p, q, x1), |b| {
                        b.id(
                            two,
                            b.app2(
                                count_lt,
                                b.app1(strip_len, b.shift(q, 0, 1)),
                                b.shift(n1, 0, 1),
                            ),
                            b.two_one(),
                        )
                    })
                });
                let br_f = b.lam("hi", p, |b| {
                    b.lam("lo", bl, |b| {
                        let hi = b.var("hi");
                        let lo = b.var("lo");
                        let n2 = b.shift(n, 0, 2);
                        let x2 = b.shift(x, 0, 2);
                        b.sigma("_1", b.id(ct, b.app1(bitlist_len, lo), n2), |b| {
                            b.id(
                                p,
                                b.app2(prepend_bits, b.shift(lo, 0, 1), b.shift(hi, 0, 1)),
                                b.shift(x2, 0, 1),
                            )
                        })
                    })
                });
                b.apps(srec1, &[ms, br_s, br_f, s])
            };
            b.lam("n", ct, |b| {
                let mc = b.lam("n_", ct, |b| {
                    b.pi("x", p, |b| {
                        let n = b.var("n_");
                        let x = b.var("x");
                        spec_of(b, n, x, b.app2(split_bits, n, x))
                    })
                });
                let cz = b.lam("x", p, |b| {
                    let x = b.var("x");
                    let ty = b.sigma("_1", b.id(ct, b.c0(count_z), b.c0(count_z)), |b| {
                        b.id(p, b.shift(x, 0, 1), b.shift(x, 0, 1))
                    });
                    b.ascribe(ty, b.pair(b.refl(ct, b.c0(count_z)), b.refl(p, x)))
                });
                let cs = b.lam("k", ct, |b| {
                    let ih_ty = b.pi("x", p, |b| {
                        let k = b.var("k");
                        let x = b.var("x");
                        spec_of(b, k, x, b.app2(split_bits, k, x))
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("x", p, |b| {
                            let mp = b.lam("x_", p, |b| {
                                let sn = b.app1(count_s, b.var("k"));
                                let x = b.var("x_");
                                spec_of(b, sn, x, b.app2(split_bits, sn, x))
                            });
                            // x = POne: SSmall POne -> (Refl, Refl : count_lt CZ (CS k) = One)
                            let p1 = {
                                let ty = b.sigma(
                                    "_1",
                                    b.id(p, b.c0(bin.pos_one), b.c0(bin.pos_one)),
                                    |b| {
                                        b.id(
                                            two,
                                            b.app2(
                                                count_lt,
                                                b.c0(count_z),
                                                b.app1(count_s, b.var("k")),
                                            ),
                                            b.two_one(),
                                        )
                                    },
                                );
                                b.ascribe(
                                    ty,
                                    b.pair(b.refl(p, b.c0(bin.pos_one)), b.refl(two, b.two_one())),
                                )
                            };
                            let step = |b: &Builder<'_>, bit1: bool| {
                                let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                                let bctor = if bit1 { bit_1 } else { bit_0 };
                                b.lam("r", p, |b| {
                                    let _ihp_ty = spec_of(
                                        b,
                                        b.app1(count_s, b.var("k")),
                                        b.var("r"),
                                        b.app2(split_bits, b.app1(count_s, b.var("k")), b.var("r")),
                                    );
                                    b.lam("_ihp", _ihp_ty, |b| {
                                        let k = b.var("k");
                                        let r = b.var("r");
                                        let ms = b.lam("s_", sb, |b| {
                                            let k = b.var("k");
                                            let r = b.var("r");
                                            let s_ = b.var("s_");
                                            let mapped = b.apps(
                                                srec0,
                                                &[
                                                    b.lam("_", sb, |_| sb),
                                                    b.lam("q", p, |b| {
                                                        b.app1(
                                                            split_small,
                                                            b.app1(pctor, b.var("q")),
                                                        )
                                                    }),
                                                    b.lam("hi", p, |b| {
                                                        b.lam("lo", bl, |b| {
                                                            b.app2(
                                                                split_full,
                                                                b.var("hi"),
                                                                b.app1(bctor, b.var("lo")),
                                                            )
                                                        })
                                                    }),
                                                    s_,
                                                ],
                                            );
                                            b.arrow(
                                                spec_of(b, k, r, s_),
                                                spec_of(
                                                    b,
                                                    b.app1(count_s, k),
                                                    b.app1(pctor, r),
                                                    mapped,
                                                ),
                                            )
                                        });
                                        let br_s = b.lam("q", p, |b| {
                                            let q = b.var("q");
                                            let k = b.var("k");
                                            let r = b.var("r");
                                            let in_ty = b.sigma("_1", b.id(p, q, r), |b| {
                                                b.id(
                                                    two,
                                                    b.app2(
                                                        count_lt,
                                                        b.app1(strip_len, b.shift(q, 0, 1)),
                                                        b.shift(k, 0, 1),
                                                    ),
                                                    b.two_one(),
                                                )
                                            });
                                            b.lam("h", in_ty, |b| {
                                                let q = b.var("q");
                                                let k = b.var("k");
                                                let r = b.var("r");
                                                let h = b.var("h");
                                                let fp =
                                                    b.lam("_z", p, |b| b.app1(pctor, b.var("_z")));
                                                let p1 = b.cong(p, p, fp, q, r, b.fst(h));
                                                // Need: strip_len (pctor q) = CS (strip_len q)
                                                // By case split on `strip_msb q`:
                                                let sl_eq = {
                                                    let mst = b.lam("st_", st, |b| {
                                                        let st_ = b.var("st_");
                                                        let lhs = b.apps(
                                                            strec0,
                                                            &[
                                                                b.lam("_", st, |_| ct),
                                                                b.lam("_t", bl, |b| {
                                                                    b.lam("c", ct, |b| b.var("c"))
                                                                }),
                                                                b.apps(
                                                                    strec0,
                                                                    &[
                                                                        b.lam("_", st, |_| st),
                                                                        b.lam("t", bl, |b| {
                                                                            b.lam("c", ct, |b| {
                                                                                b.app2(
                                                                                    strip_mk,
                                                                                    b.app1(
                                                                                        bctor,
                                                                                        b.var("t"),
                                                                                    ),
                                                                                    b.app1(
                                                                                        count_s,
                                                                                        b.var("c"),
                                                                                    ),
                                                                                )
                                                                            })
                                                                        }),
                                                                        st_,
                                                                    ],
                                                                ),
                                                            ],
                                                        );
                                                        let rhs = b.app1(
                                                            count_s,
                                                            b.apps(
                                                                strec0,
                                                                &[
                                                                    b.lam("_", st, |_| ct),
                                                                    b.lam("_t", bl, |b| {
                                                                        b.lam("c", ct, |b| {
                                                                            b.var("c")
                                                                        })
                                                                    }),
                                                                    st_,
                                                                ],
                                                            ),
                                                        );
                                                        b.id(ct, lhs, rhs)
                                                    });
                                                    b.apps(
                                                        strec0,
                                                        &[
                                                            mst,
                                                            b.lam("_t", bl, |b| {
                                                                b.lam("c", ct, |b| {
                                                                    b.refl(
                                                                        ct,
                                                                        b.app1(count_s, b.var("c")),
                                                                    )
                                                                })
                                                            }),
                                                            b.app1(strip_msb, q),
                                                        ],
                                                    )
                                                };
                                                let p2 = b.transport(
                                                    ct,
                                                    b.lam("w", ct, |b| {
                                                        b.id(
                                                            two,
                                                            b.app2(
                                                                count_lt,
                                                                b.var("w"),
                                                                b.app1(count_s, b.var("k")),
                                                            ),
                                                            b.two_one(),
                                                        )
                                                    }),
                                                    b.app1(count_s, b.app1(strip_len, q)),
                                                    b.app1(strip_len, b.app1(pctor, q)),
                                                    b.sym(
                                                        ct,
                                                        b.app1(strip_len, b.app1(pctor, q)),
                                                        b.app1(count_s, b.app1(strip_len, q)),
                                                        sl_eq,
                                                    ),
                                                    b.snd(h),
                                                );
                                                let out_ty = b.sigma(
                                                    "_1",
                                                    b.id(p, b.app1(pctor, q), b.app1(pctor, r)),
                                                    |b| {
                                                        b.id(
                                                            two,
                                                            b.app2(
                                                                count_lt,
                                                                b.app1(
                                                                    strip_len,
                                                                    b.app1(pctor, b.shift(q, 0, 1)),
                                                                ),
                                                                b.app1(count_s, b.shift(k, 0, 1)),
                                                            ),
                                                            b.two_one(),
                                                        )
                                                    },
                                                );
                                                b.ascribe(out_ty, b.pair(p1, p2))
                                            })
                                        });
                                        let br_f = b.lam("hi", p, |b| {
                                            b.lam("lo", bl, |b| {
                                                let hi = b.var("hi");
                                                let lo = b.var("lo");
                                                let k = b.var("k");
                                                let r = b.var("r");
                                                let in_ty = b.sigma(
                                                    "_1",
                                                    b.id(ct, b.app1(bitlist_len, lo), k),
                                                    |b| {
                                                        b.id(
                                                            p,
                                                            b.app2(
                                                                prepend_bits,
                                                                b.shift(lo, 0, 1),
                                                                b.shift(hi, 0, 1),
                                                            ),
                                                            b.shift(r, 0, 1),
                                                        )
                                                    },
                                                );
                                                b.lam("h", in_ty, |b| {
                                                    let hi = b.var("hi");
                                                    let lo = b.var("lo");
                                                    let k = b.var("k");
                                                    let r = b.var("r");
                                                    let h = b.var("h");
                                                    let fc = b.lam("_z", ct, |b| {
                                                        b.app1(count_s, b.var("_z"))
                                                    });
                                                    let p1 = b.cong(
                                                        ct,
                                                        ct,
                                                        fc,
                                                        b.app1(bitlist_len, lo),
                                                        k,
                                                        b.fst(h),
                                                    );
                                                    let fp = b.lam("_z", p, |b| {
                                                        b.app1(pctor, b.var("_z"))
                                                    });
                                                    let p2 = b.cong(
                                                        p,
                                                        p,
                                                        fp,
                                                        b.app2(prepend_bits, lo, hi),
                                                        r,
                                                        b.snd(h),
                                                    );
                                                    let out_ty = b.sigma(
                                                        "_1",
                                                        b.id(
                                                            ct,
                                                            b.app1(
                                                                count_s,
                                                                b.app1(bitlist_len, lo),
                                                            ),
                                                            b.app1(count_s, k),
                                                        ),
                                                        |b| {
                                                            b.id(
                                                                p,
                                                                b.app1(
                                                                    pctor,
                                                                    b.app2(
                                                                        prepend_bits,
                                                                        b.shift(lo, 0, 1),
                                                                        b.shift(hi, 0, 1),
                                                                    ),
                                                                ),
                                                                b.app1(pctor, b.shift(r, 0, 1)),
                                                            )
                                                        },
                                                    );
                                                    b.ascribe(out_ty, b.pair(p1, p2))
                                                })
                                            })
                                        });
                                        b.apps(
                                            b.apps(
                                                srec0,
                                                &[ms, br_s, br_f, b.app2(split_bits, k, r)],
                                            ),
                                            &[b.apps(b.var("ih"), &[r])],
                                        )
                                    })
                                })
                            };
                            b.apps(prec, &[mp, p1, step(b, false), step(b, true), b.var("x")])
                        })
                    })
                });
                b.apps(crec, &[mc, cz, cs, b.var("n")])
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
        |b| {
            let ct = b.c0(count);
            let bi = b.c0(bin.bin_int);
            b.pi("n", ct, |b| {
                b.id(
                    bi,
                    b.app1(bitlist_to_bin, b.app1(bitlist_zeros, b.var("n"))),
                    b.c0(bin.bin_zero),
                )
            })
        },
        |b| {
            let ct = b.c0(count);
            let bi = b.c0(bin.bin_int);
            let crec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.id(
                        bi,
                        b.app1(bitlist_to_bin, b.app1(bitlist_zeros, b.var("n_"))),
                        b.c0(bin.bin_zero),
                    )
                });
                let cz = b.refl(bi, b.c0(bin.bin_zero));
                let cs = b.lam("j", ct, |b| {
                    let j = b.var("j");
                    let ih_ty = b.id(
                        bi,
                        b.app1(bitlist_to_bin, b.app1(bitlist_zeros, j)),
                        b.c0(bin.bin_zero),
                    );
                    b.lam("ih", ih_ty, |b| {
                        let j = b.var("j");
                        let f = b.lam("_z", bi, |b| b.app1(arith.bin_double, b.var("_z")));
                        b.cong(
                            bi,
                            bi,
                            f,
                            b.app1(bitlist_to_bin, b.app1(bitlist_zeros, j)),
                            b.c0(bin.bin_zero),
                            b.var("ih"),
                        )
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    let zeros_len = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            b.pi("n", ct, |b| {
                b.id(
                    ct,
                    b.app1(bitlist_len, b.app1(bitlist_zeros, b.var("n"))),
                    b.var("n"),
                )
            })
        },
        |b| {
            let ct = b.c0(count);
            let crec = b.c_level(count_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.id(
                        ct,
                        b.app1(bitlist_len, b.app1(bitlist_zeros, b.var("n_"))),
                        b.var("n_"),
                    )
                });
                let cz = b.refl(ct, b.c0(count_z));
                let cs = b.lam("j", ct, |b| {
                    let j = b.var("j");
                    let ih_ty = b.id(ct, b.app1(bitlist_len, b.app1(bitlist_zeros, j)), j);
                    b.lam("ih", ih_ty, |b| {
                        let j = b.var("j");
                        let f = b.lam("_z", ct, |b| b.app1(count_s, b.var("_z")));
                        b.cong(
                            ct,
                            ct,
                            f,
                            b.app1(bitlist_len, b.app1(bitlist_zeros, j)),
                            j,
                            b.var("ih"),
                        )
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    let pad_to_bits_len = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            b.pi("n", ct, |b| {
                b.pi("q", p, |b| {
                    b.id(
                        ct,
                        b.app1(bitlist_len, b.app2(pad_to_bits, b.var("n"), b.var("q"))),
                        b.var("n"),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let crec = b.c_level(count_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.pi("q", p, |b| {
                        b.id(
                            ct,
                            b.app1(bitlist_len, b.app2(pad_to_bits, b.var("n_"), b.var("q"))),
                            b.var("n_"),
                        )
                    })
                });
                let cz = b.lam("_q", p, |b| b.refl(ct, b.c0(count_z)));
                let cs = b.lam("k", ct, |b| {
                    let ih_ty = b.pi("q", p, |b| {
                        b.id(
                            ct,
                            b.app1(bitlist_len, b.app2(pad_to_bits, b.var("k"), b.var("q"))),
                            b.var("k"),
                        )
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("q", p, |b| {
                            let k = b.var("k");
                            let mp = b.lam("q_", p, |b| {
                                b.id(
                                    ct,
                                    b.app1(
                                        bitlist_len,
                                        b.app2(
                                            pad_to_bits,
                                            b.app1(count_s, b.var("k")),
                                            b.var("q_"),
                                        ),
                                    ),
                                    b.app1(count_s, b.var("k")),
                                )
                            });
                            let fc = b.lam("_z", ct, |b| b.app1(count_s, b.var("_z")));
                            let p1 = b.cong(
                                ct,
                                ct,
                                fc,
                                b.app1(bitlist_len, b.app1(bitlist_zeros, k)),
                                k,
                                b.app1(zeros_len, k),
                            );
                            let step = |b: &Builder<'_>| {
                                b.lam("r", p, |b| {
                                    let r = b.var("r");
                                    let _ihp_ty = b.id(
                                        ct,
                                        b.app1(
                                            bitlist_len,
                                            b.app2(pad_to_bits, b.app1(count_s, b.var("k")), r),
                                        ),
                                        b.app1(count_s, b.var("k")),
                                    );
                                    b.lam("_ihp", _ihp_ty, |b| {
                                        let r = b.var("r");
                                        let k = b.var("k");
                                        let fc = b.lam("_z", ct, |b| b.app1(count_s, b.var("_z")));
                                        b.cong(
                                            ct,
                                            ct,
                                            fc,
                                            b.app1(bitlist_len, b.app2(pad_to_bits, k, r)),
                                            k,
                                            b.apps(b.var("ih"), &[r]),
                                        )
                                    })
                                })
                            };
                            b.apps(prec, &[mp, p1, step(b), step(b), b.var("q")])
                        })
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    let bitlist_to_bin_pad = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let two = b.two();
            b.pi("n", ct, |b| {
                b.pi("q", p, |b| {
                    let n = b.var("n");
                    let q = b.var("q");
                    b.arrow(
                        b.id(two, b.app2(count_lt, b.app1(strip_len, q), n), b.two_one()),
                        b.id(
                            bi,
                            b.app1(bitlist_to_bin, b.app2(pad_to_bits, n, q)),
                            b.app1(bin.bin_pos_ctor, q),
                        ),
                    )
                })
            })
        },
        |b| {
            let ct = b.c0(count);
            let p = b.c0(bin.bin_pos);
            let bi = b.c0(bin.bin_int);
            let bl = b.c0(bit_list);
            let st = b.c0(strip_ty);
            let two = b.two();
            let crec = b.c_level(count_rec, 0);
            let prec = b.c_level(bin.pos_rec, 0);
            let strec0 = b.c_level(strip_rec, 0);
            let two_disc_local = |b: &Builder<'_>, goal: TermHandle, eq: TermHandle| {
                let z = b.two_zero();
                let o = b.two_one();
                let motive = b.lam("_d_w", two, |b| {
                    let w = b.var("_d_w");
                    b.lam("_d_p", b.id(two, z, w), |b| {
                        let w = b.var("_d_w");
                        let goal2 = b.shift(goal, 0, 2);
                        let dm = b.lam("_d_b", two, |b| b.type_n(0));
                        b.case_two(dm, b.id(two, z, z), goal2, w)
                    })
                });
                b.id_elim(motive, b.refl(two, z), o, eq)
            };
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.pi("q", p, |b| {
                        let n = b.var("n_");
                        let q = b.var("q");
                        b.arrow(
                            b.id(two, b.app2(count_lt, b.app1(strip_len, q), n), b.two_one()),
                            b.id(
                                bi,
                                b.app1(bitlist_to_bin, b.app2(pad_to_bits, n, q)),
                                b.app1(bin.bin_pos_ctor, q),
                            ),
                        )
                    })
                });
                let cz = b.lam("q", p, |b| {
                    let q = b.var("q");
                    // count_lt (strip_len q) CZ = Zero for all q (by case split on strip_len q)
                    let h_ty = b.id(
                        two,
                        b.app2(count_lt, b.app1(strip_len, q), b.c0(count_z)),
                        b.two_one(),
                    );
                    b.lam("h", h_ty, |b| {
                        let q = b.var("q");
                        let mc = b.lam("c_", ct, |b| {
                            let c_ = b.var("c_");
                            let q1 = b.shift(q, 0, 1);
                            b.arrow(
                                b.id(two, b.app2(count_lt, c_, b.c0(count_z)), b.two_one()),
                                b.id(
                                    bi,
                                    b.app1(bitlist_to_bin, b.app2(pad_to_bits, b.c0(count_z), q1)),
                                    b.app1(bin.bin_pos_ctor, q1),
                                ),
                            )
                        });
                        let br0 = b.lam("h0", b.id(two, b.two_zero(), b.two_one()), |b| {
                            let q = b.var("q");
                            two_disc_local(
                                b,
                                b.id(bi, b.c0(bin.bin_zero), b.app1(bin.bin_pos_ctor, q)),
                                b.var("h0"),
                            )
                        });
                        let brs = b.lam("_j", ct, |b| {
                            let ih_ty = b.arrow(
                                b.id(
                                    two,
                                    b.app2(count_lt, b.var("_j"), b.c0(count_z)),
                                    b.two_one(),
                                ),
                                b.id(bi, b.c0(bin.bin_zero), b.app1(bin.bin_pos_ctor, b.var("q"))),
                            );
                            b.lam("_ihc", ih_ty, |b| {
                                b.lam("h0", b.id(two, b.two_zero(), b.two_one()), |b| {
                                    let q = b.var("q");
                                    two_disc_local(
                                        b,
                                        b.id(bi, b.c0(bin.bin_zero), b.app1(bin.bin_pos_ctor, q)),
                                        b.var("h0"),
                                    )
                                })
                            })
                        });
                        b.apps(
                            b.apps(crec, &[mc, br0, brs, b.app1(strip_len, q)]),
                            &[b.var("h")],
                        )
                    })
                });
                let cs = b.lam("k", ct, |b| {
                    let ih_ty = b.pi("q", p, |b| {
                        let k = b.var("k");
                        let q = b.var("q");
                        b.arrow(
                            b.id(two, b.app2(count_lt, b.app1(strip_len, q), k), b.two_one()),
                            b.id(
                                bi,
                                b.app1(bitlist_to_bin, b.app2(pad_to_bits, k, q)),
                                b.app1(bin.bin_pos_ctor, q),
                            ),
                        )
                    });
                    b.lam("ih", ih_ty, |b| {
                        b.lam("q", p, |b| {
                            let mp = b.lam("q_", p, |b| {
                                let sn = b.app1(count_s, b.var("k"));
                                let q = b.var("q_");
                                b.arrow(
                                    b.id(
                                        two,
                                        b.app2(count_lt, b.app1(strip_len, q), sn),
                                        b.two_one(),
                                    ),
                                    b.id(
                                        bi,
                                        b.app1(bitlist_to_bin, b.app2(pad_to_bits, sn, q)),
                                        b.app1(bin.bin_pos_ctor, q),
                                    ),
                                )
                            });
                            let p1 = b.lam("_h", b.id(two, b.two_one(), b.two_one()), |b| {
                                let k = b.var("k");
                                let fo = b.lam("_z", bi, |b| b.app1(arith.bin_odd, b.var("_z")));
                                b.cong(
                                    bi,
                                    bi,
                                    fo,
                                    b.app1(bitlist_to_bin, b.app1(bitlist_zeros, k)),
                                    b.c0(bin.bin_zero),
                                    b.app1(bitlist_to_bin_zeros, k),
                                )
                            });
                            let step = |b: &Builder<'_>, bit1: bool| {
                                let pctor = if bit1 { bin.pos_x1 } else { bin.pos_x0 };
                                let bctor = if bit1 { bit_1 } else { bit_0 };
                                let bop = if bit1 {
                                    arith.bin_odd
                                } else {
                                    arith.bin_double
                                };
                                b.lam("r", p, |b| {
                                    let sn = b.app1(count_s, b.var("k"));
                                    let r = b.var("r");
                                    let ihp_ty = b.arrow(
                                        b.id(
                                            two,
                                            b.app2(count_lt, b.app1(strip_len, r), sn),
                                            b.two_one(),
                                        ),
                                        b.id(
                                            bi,
                                            b.app1(bitlist_to_bin, b.app2(pad_to_bits, sn, r)),
                                            b.app1(bin.bin_pos_ctor, r),
                                        ),
                                    );
                                    b.lam("_ihp", ihp_ty, |b| {
                                        let r = b.var("r");
                                        let sn = b.app1(count_s, b.var("k"));
                                        let h_ty = b.id(
                                            two,
                                            b.app2(
                                                count_lt,
                                                b.app1(strip_len, b.app1(pctor, r)),
                                                sn,
                                            ),
                                            b.two_one(),
                                        );
                                        b.lam("h", h_ty, |b| {
                                            let r = b.var("r");
                                            let k = b.var("k");
                                            // Transport h along `strip_len (pctor r) = CS (strip_len r)`
                                            let mst = b.lam("st_", st, |b| {
                                                let st_ = b.var("st_");
                                                let k1 = b.shift(k, 0, 1);
                                                let lhs_c = b.apps(
                                                    strec0,
                                                    &[
                                                        b.lam("_", st, |_| ct),
                                                        b.lam("_t", bl, |b| {
                                                            b.lam("c", ct, |b| b.var("c"))
                                                        }),
                                                        b.apps(
                                                            strec0,
                                                            &[
                                                                b.lam("_", st, |_| st),
                                                                b.lam("t", bl, |b| {
                                                                    b.lam("c", ct, |b| {
                                                                        b.app2(
                                                                            strip_mk,
                                                                            b.app1(
                                                                                bctor,
                                                                                b.var("t"),
                                                                            ),
                                                                            b.app1(
                                                                                count_s,
                                                                                b.var("c"),
                                                                            ),
                                                                        )
                                                                    })
                                                                }),
                                                                st_,
                                                            ],
                                                        ),
                                                    ],
                                                );
                                                let rhs_c = b.apps(
                                                    strec0,
                                                    &[
                                                        b.lam("_", st, |_| ct),
                                                        b.lam("_t", bl, |b| {
                                                            b.lam("c", ct, |b| b.var("c"))
                                                        }),
                                                        st_,
                                                    ],
                                                );
                                                b.arrow(
                                                    b.id(
                                                        two,
                                                        b.app2(
                                                            count_lt,
                                                            lhs_c,
                                                            b.app1(count_s, k1),
                                                        ),
                                                        b.two_one(),
                                                    ),
                                                    b.id(
                                                        two,
                                                        b.app2(count_lt, rhs_c, k1),
                                                        b.two_one(),
                                                    ),
                                                )
                                            });
                                            let h_r = b.apps(
                                                b.apps(
                                                    strec0,
                                                    &[
                                                        mst,
                                                        b.lam("_t", bl, |b| {
                                                            b.lam("c", ct, |b| {
                                                                let k = b.var("k");
                                                                let c = b.var("c");
                                                                b.lam(
                                                                    "x",
                                                                    b.id(
                                                                        two,
                                                                        b.app2(count_lt, c, k),
                                                                        b.two_one(),
                                                                    ),
                                                                    |b| b.var("x"),
                                                                )
                                                            })
                                                        }),
                                                        b.app1(strip_msb, r),
                                                    ],
                                                ),
                                                &[b.var("h")],
                                            );
                                            let eq_r = b.apps(b.var("ih"), &[r, h_r]);
                                            let f = b.lam("_z", bi, |b| b.app1(bop, b.var("_z")));
                                            b.cong(
                                                bi,
                                                bi,
                                                f,
                                                b.app1(bitlist_to_bin, b.app2(pad_to_bits, k, r)),
                                                b.app1(bin.bin_pos_ctor, r),
                                                eq_r,
                                            )
                                        })
                                    })
                                })
                            };
                            b.apps(prec, &[mp, p1, step(b, false), step(b, true), b.var("q")])
                        })
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // (j) `round_up_pos_zeros` :
    //     Π(n : Count) (q : BinPos). Id BinPos (round_up_pos q (bitlist_zeros n)) q
    //     Since `bitlist_rem_info (bitlist_zeros n) = MkRI Zero Zero` for ALL `n`!
    let rem_info_zeros = push_def(
        arena,
        declarations,
        |b| {
            let ct = b.c0(count);
            let ri = b.c0(rem_info_ty);
            b.pi("n", ct, |b| {
                b.id(
                    ri,
                    b.app1(bitlist_rem_info, b.app1(bitlist_zeros, b.var("n"))),
                    b.app2(ri_mk, b.two_zero(), b.two_zero()),
                )
            })
        },
        |b| {
            let ct = b.c0(count);
            let ri = b.c0(rem_info_ty);
            let crec = b.c_level(count_rec, 0);
            let zz = b.app2(ri_mk, b.two_zero(), b.two_zero());
            b.lam("n", ct, |b| {
                let m = b.lam("n_", ct, |b| {
                    b.id(
                        ri,
                        b.app1(bitlist_rem_info, b.app1(bitlist_zeros, b.var("n_"))),
                        zz,
                    )
                });
                let cz = b.refl(ri, zz);
                let cs = b.lam("j", ct, |b| {
                    let ih_ty = b.id(
                        ri,
                        b.app1(bitlist_rem_info, b.app1(bitlist_zeros, b.var("j"))),
                        zz,
                    );
                    b.lam("ih", ih_ty, |b| {
                        // Case split on j: CZ => Refl; CS _ => ih!
                        let mj = b.lam("j_", ct, |b| {
                            let j_ = b.var("j_");
                            b.arrow(
                                b.id(ri, b.app1(bitlist_rem_info, b.app1(bitlist_zeros, j_)), zz),
                                b.id(
                                    ri,
                                    b.app1(
                                        bitlist_rem_info,
                                        b.app1(bit_0, b.app1(bitlist_zeros, j_)),
                                    ),
                                    zz,
                                ),
                            )
                        });
                        let bz = b.lam("_h", b.id(ri, zz, zz), |_| b.refl(ri, zz));
                        let bs = b.lam("k", ct, |b| {
                            let k = b.var("k");
                            let ih2_ty = b.arrow(
                                b.id(ri, b.app1(bitlist_rem_info, b.app1(bitlist_zeros, k)), zz),
                                b.id(
                                    ri,
                                    b.app1(
                                        bitlist_rem_info,
                                        b.app1(bit_0, b.app1(bitlist_zeros, k)),
                                    ),
                                    zz,
                                ),
                            );
                            b.lam("_ih2", ih2_ty, |b| {
                                let sk = b.app1(count_s, b.var("k"));
                                b.lam(
                                    "h",
                                    b.id(
                                        ri,
                                        b.app1(bitlist_rem_info, b.app1(bitlist_zeros, sk)),
                                        zz,
                                    ),
                                    |b| b.var("h"),
                                )
                            })
                        });
                        b.apps(b.apps(crec, &[mj, bz, bs, b.var("j")]), &[b.var("ih")])
                    })
                });
                b.apps(crec, &[m, cz, cs, b.var("n")])
            })
        },
    )?;

    // (k) `narrow_widen_mag : Π(mag : BinPos). Id NarrowRes (narrow_mag (widen_mag mag)) (NFin mag)`
    //     Helper lemma for `narrow_norm` on `(exp32, zeros29 ++ frac23)` when `exp32 <= 254` (`mag32 != 0x7f80_0000`)!
    //     Wait: `pos_eq (prepend_bits frac23 exp32) 0x7f80_0000 = Zero` whenever `exp32` is NOT `255`!
    //     Even better: check `pos_eq` in `narrow_norm` ONLY on the round-up branch (`round_up == One`)!
    //     WAIT A SECOND!! Look at `narrow_norm` above:
    //     In `narrow_norm`, when `rem29` is all zeros, `round_up_pos` returns `mag32` UNCHANGED, AND
    //     `mag32` CANNOT equal `0x7f80_0000` (since `exp32 <= 254`)!
    //     If `narrow_norm` ONLY checks overflow (`pos_eq (pos_succ mag32) 0x7f80_0000`) inside the `round_up == One` branch,
    //     then when `rem29 = zeros29` (`round_up == Zero`), `narrow_norm exp32 (zeros29 ++ frac23)` reduces
    //     IMMEDIATELY to **`NFin (prepend_bits frac23 exp32)`** WITHOUT EVEN CALLING `pos_eq`!!
    //     WHOA!! Let's check that! Can an unrounded normal Binary32 (`exp32 <= 254`) EVER be `0x7f80_0000` (`exp32 == 255`)?
    //     NO!! ONLY rounding up (`pos_succ`) can turn `0x7f7f_ffff` into `0x7f80_0000`!!
    //     Let's update `narrow_norm` right here — actually `narrow_norm` is already emitted above, so let's
    //     keep the clean helper right in `narrow_norm` on our next edit, or check!
    //     Wait: we can just edit `narrow_norm` right now before emitting `narrow_widen_mag`!
    //     Actually we're writing the whole file in one go right now, so let's check `narrow_norm` above —
    //     we haven't saved yet? No, we ARE writing the file right now! Let's rewrite `narrow_norm` above?
    //     Let's define `narrow_norm_inline` or wait: we can just use `round_up_pos_or_inf` right here!
    //     Wait: `narrow_mag` above already used `narrow_norm`! That's easy — after `write_file`, we'll make
    //     that 5-line improvement to `narrow_norm` (check overflow only when rounding up!) so `narrow_widen_mag`
    //     needs ZERO `pos_eq` inequality proofs!

    // Helper: `narrow_norm_exact` (assuming `narrow_norm` checks overflow only on round-up):
    // When `rem29 = zeros29`, `bitlist_rem_info zeros29 = MkRI Zero Zero` -> `up = Zero` -> `NFin (prepend_bits frac23 exp32)`!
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
        bitlist_to_bin_zeros,
        zeros_len,
        pad_to_bits_len,
        bitlist_to_bin_pad,
        rem_info_zeros,
    })
}

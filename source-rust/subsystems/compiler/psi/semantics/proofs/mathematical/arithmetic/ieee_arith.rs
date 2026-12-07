//! Checked bit-exact IEEE-754 binary32/binary64 arithmetic operations and exact
//! widening-roundtrip theorem over `IeeeMeaning` (`BinInt`-backed) inside the
//! mathematical kernel, with zero kernel assumptions.

use super::*;

/// Checked basic IEEE-754 meaning operations (`negate`, `min`, `max`, exact widening
/// `f32 -> f64`, and nearest-even narrowing `f64 -> f32`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeBasicOps {
    pub bit_list: u32,
    pub bit_nil: u32,
    pub bit_0: u32,
    pub bit_1: u32,
    pub bit_list_rec: u32,
    pub count: u32,
    pub count_z: u32,
    pub count_s: u32,
    pub count_rec: u32,
    pub split_bits_ty: u32,
    pub split_small: u32,
    pub split_full: u32,
    pub split_bits_rec: u32,
    pub split_bits: u32,
    pub prepend_bits: u32,
    pub prepend_zeros: u32,
    pub bitlist_all_zero: u32,
    pub ieee_negate: u32,
    pub ieee_min: u32,
    pub ieee_max: u32,
    pub ieee_widen_32_to_64: u32,
    pub ieee_narrow_64_to_32: u32,
    // Internal declarations shared with `IeeeNarrowWidenLaw`.
    pub(super) strip_ty: u32,
    pub(super) strip_mk: u32,
    pub(super) strip_rec: u32,
    pub(super) sl_ty: u32,
    pub(super) sl_mk: u32,
    pub(super) sl_rec: u32,
    pub(super) narrow_ty: u32,
    pub(super) narrow_zero: u32,
    pub(super) narrow_inf: u32,
    pub(super) narrow_fin: u32,
    pub(super) narrow_rec: u32,
    pub(super) rem_info_ty: u32,
    pub(super) ri_mk: u32,
    pub(super) ri_rec: u32,
    pub(super) strip_msb: u32,
    pub(super) split_bitlist: u32,
    pub(super) bitlist_all_one: u32,
    pub(super) bitlist_to_bin: u32,
    pub(super) pad_to_bits: u32,
    pub(super) bitlist_rem_info: u32,
    pub(super) round_up_pos: u32,
    pub(super) widen_sub_dispatch: u32,
    pub(super) widen_mag: u32,
    pub(super) narrow_sub: u32,
    pub(super) narrow_norm: u32,
    pub(super) narrow_after_7: u32,
    pub(super) narrow_after_52: u32,
    pub(super) narrow_mag: u32,
    pub(super) wrap_narrow_res: u32,
}

/// Checked zero-axiom widening roundtrip theorem
/// `∀ x : IeeeMeaning. ieee_narrow_64_to_32 (ieee_widen_32_to_64 x) = x`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeNarrowWidenLaw {
    pub ieee_narrow_widen_32: u32,
}

/// Checked IEEE-754 binary32/binary64 arithmetic operations across all four IEEE-754
/// rounding directions (`RNE`, `RTZ`, `RTP`, `RTN`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeArithOps {
    pub fmt_ty: u32,
    pub fmt_32: u32,
    pub fmt_64: u32,
    pub fmt_rec: u32,
    pub dir_ty: u32,
    pub dir_rne: u32,
    pub dir_rtz: u32,
    pub dir_rtp: u32,
    pub dir_rtn: u32,
    pub dir_rec: u32,
    pub dec_ty: u32,
    pub dec_mk: u32,
    pub dec_rec: u32,
    pub ieee_decode: u32,
    pub ieee_round_dyadic: u32,
    pub ieee_add: u32,
    pub ieee_sub: u32,
    pub ieee_mul: u32,
    pub ieee_fma: u32,
    pub ieee_from_bin_int: u32,
    pub pos_bit_len: u32,
    pub pos_to_count: u32,
}

/// Checked bit-exact IEEE-754 binary32/binary64 division (`ieee_div`) and square root
/// (`ieee_sqrt`) across all four rounding directions, with witness-verified evaluation
/// lemmas (`ieee_div_fin_eq`, `ieee_sqrt_fin_eq`) that check in pure binary `Refl`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct IeeeDivSqrtOps {
    pub div_num: u32,
    pub div_den: u32,
    pub div_exp: u32,
    pub sqrt_rad: u32,
    pub sqrt_exp: u32,
    pub ieee_div_from_qr: u32,
    pub ieee_div: u32,
    pub ieee_div_fin_eq: u32,
    pub ieee_sqrt: u32,
    pub ieee_sqrt_fin_eq: u32,
}

fn count_lit(b: &Builder<'_>, cz: u32, cs: u32, n: u32) -> TermHandle {
    let mut t = b.c0(cz);
    for _ in 0..n {
        t = b.app1(cs, t);
    }
    t
}

fn pos_lit(b: &Builder<'_>, bin: BinaryOps, n: u128) -> TermHandle {
    let mut arena = b.arena.borrow_mut();
    bin_pos_literal(&mut arena, bin, n)
}

fn bi_lit(b: &Builder<'_>, bin: BinaryOps, neg: bool, mag: u128) -> TermHandle {
    let mut arena = b.arena.borrow_mut();
    bin_int_literal(&mut arena, bin, neg, mag)
}

fn two_not(b: &Builder<'_>, x: TermHandle) -> TermHandle {
    let m = b.lam("_", b.two(), |b| b.two());
    b.case_two(m, b.two_one(), b.two_zero(), x)
}

fn two_and(b: &Builder<'_>, x: TermHandle, y: TermHandle) -> TermHandle {
    let m = b.lam("_", b.two(), |b| b.two());
    b.case_two(m, b.two_zero(), y, x)
}

fn two_or(b: &Builder<'_>, x: TermHandle, y: TermHandle) -> TermHandle {
    let m = b.lam("_", b.two(), |b| b.two());
    b.case_two(m, y, b.two_one(), x)
}

fn two_xor(b: &Builder<'_>, x: TermHandle, y: TermHandle) -> TermHandle {
    let m = b.lam("_", b.two(), |b| b.two());
    b.case_two(m, y, two_not(b, y), x)
}

fn bind_pis(
    b: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(b),
        [(name, ty), rest @ ..] => b.pi(name, *ty, |b| bind_pis(b, rest, body)),
    }
}

fn bind_lams(
    b: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(b),
        [(name, ty), rest @ ..] => b.lam(name, *ty, |b| bind_lams(b, rest, body)),
    }
}

fn bind_lams_shifted(
    b: &Builder<'_>,
    binders: &[(&'static str, TermHandle)],
    depth: u32,
    body: impl FnOnce(&Builder<'_>) -> TermHandle,
) -> TermHandle {
    match binders {
        [] => body(b),
        [(name, ty), rest @ ..] => {
            let shifted = if depth == 0 {
                *ty
            } else {
                b.shift(*ty, 0, depth)
            };
            b.lam(name, shifted, |b| {
                bind_lams_shifted(b, rest, depth + 1, body)
            })
        }
    }
}

fn fold_arrows(b: &Builder<'_>, hyps: &[TermHandle], goal: TermHandle) -> TermHandle {
    hyps.iter().rev().fold(goal, |acc, &h| b.arrow(h, acc))
}

/// Emit checked basic IEEE-754 operations (`negate`, `min`, `max`, `widen_32_to_64`,
/// `narrow_64_to_32`) and the zero-axiom theorem `ieee_narrow_widen_32`.
pub(super) fn emit_ieee_basic_ops(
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

/// Emit the zero-axiom proof of `ieee_narrow_widen_32` over [`IeeeBasicOps`].
pub(super) fn emit_ieee_narrow_widen_law(
    arena: &mut TermArena,
    declarations: &mut Vec<Declaration>,
    bin: BinaryOps,
    arith: BinaryArithOps,
    ieee: IeeeOps,
    basic: IeeeBasicOps,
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
        bitlist_all_zero: _,
        ieee_negate: _,
        ieee_min: _,
        ieee_max: _,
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
        narrow_rec: _,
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
    } = basic;

    let shl4 = |b: &Builder<'_>, x: TermHandle| {
        b.app1(
            bin.pos_x0,
            b.app1(bin.pos_x0, b.app1(bin.pos_x0, b.app1(bin.pos_x0, x))),
        )
    };

    // 14. Zero-axiom proof of `ieee_narrow_widen_32`:
    //     Π(x : IeeeMeaning). Id IeeeMeaning (ieee_narrow_64_to_32 (ieee_widen_32_to_64 x)) x
    //
    //     We prove five tiny BitList/SplitBits lemmas:
    //     (a) `split_bits_prepend_exact`:
    //         For every `n : Count`, `lo : BitList` of length `n` (here proved directly for
    //         the exact patterns we produce: `prepend_zeros`, `strip_msb`, `pad_to_bits`, `split_bits`):
    //         - `strip_msb_roundtrip`: ∀ q. prepend_bits (strip_tail q) POne = q
    //         - `split_bits_roundtrip`: ∀ n p. match split_bits n p with SSmall q => q = p | SFull hi lo => prepend_bits lo hi = p
    //         - `split_prepend_zeros_29`: ∀ e lo (len 23). split_bits 52 (prepend_zeros 29 (prepend_bits lo e)) = SFull e (zeros29 ++ lo)
    //         - `narrow_widen_mag`: ∀ p. Id NarrowRes (narrow_mag (widen_mag p)) (NFin p)
    //     Let's emit these cleanly!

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

/// Emit checked bit-exact IEEE-754 binary32/binary64 arithmetic operations
/// (`ieee_round_dyadic`, `ieee_add`, `ieee_sub`, `ieee_mul`, `ieee_fma`,
/// `ieee_from_bin_int`) across all four IEEE-754 rounding directions.
pub(super) fn emit_ieee_arith_ops(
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

/// Emit checked bit-exact IEEE-754 binary32/binary64 division (`ieee_div`) and square root
/// (`ieee_sqrt`) plus pure-binary witness-verified evaluation lemmas (`ieee_div_fin_eq`,
/// `ieee_sqrt_fin_eq`) with zero kernel assumptions.
pub(super) fn emit_ieee_div_sqrt_ops(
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

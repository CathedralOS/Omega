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
    let prepend_bits = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let pos_type = (decl bin.bin_pos);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [l: bl] {
            let c_0 = (lam [_t: bl, ih: (arrow pos_type, pos_type), hi: pos_type]
                (call bin.pos_x0, (apply (var ih), (var hi))));
            let c_1 = (lam [_t: bl, ih: (arrow pos_type, pos_type), hi: pos_type]
                (call bin.pos_x1, (apply (var ih), (var hi))));
            (apply rec, (lam [_: bl] (arrow pos_type, pos_type)), (lam [hi: pos_type] (var hi)), c_0, c_1, (var l))
        })
    }?;

    // 8. prepend_zeros : Count -> BinPos -> BinPos
    let prepend_zeros = define_term! { arena, declarations,
        let ct = (decl count);
        let pos_type = (decl bin.bin_pos);
        let rec = (decl_level count_rec, 0);
        (arrow (decl count), (decl bin.bin_pos), (decl bin.bin_pos))
        := (lam [n: ct] {
            let cs = (lam [_k: ct, ih: (arrow pos_type, pos_type), x: pos_type]
                (call bin.pos_x0, (apply (var ih), (var x))));
            (apply rec, (lam [_: ct] (arrow pos_type, pos_type)), (lam [x: pos_type] (var x)), cs, (var n))
        })
    }?;

    // 9. split_bits : Count -> BinPos -> SplitBits
    let split_bits = define_term! { arena, declarations, |builder|
            let ct = (decl count);
            let pos_type = (decl bin.bin_pos);
            let sb = (decl split_bits_ty);
            let bl = (decl bit_list);
            let crec = (decl_level count_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            let srec = (decl_level split_bits_rec, 0);
            (arrow (decl count), (decl bin.bin_pos), (decl split_bits_ty))
            := {
                let mc = (lam [_: ct] (arrow pos_type, sb));
                let cz = (lam [x: pos_type] (call split_full, (var x), (decl bit_nil)));
                let cs = (lam [_k: ct, ih: (arrow pos_type, sb), x: pos_type] {
                    let step = (expr |builder: &Builder<'_>, bit1: bool| kernel_term!(builder, {
        let pctor = (expr if bit1 { bin.pos_x1 } else { bin.pos_x0 });
        let bctor = (expr if bit1 { bit_1 } else { bit_0 });
        (lam [r: pos_type, _ihp: sb] {
            let br_f = (lam [hi: pos_type, lo: bl] (call split_full, (var hi), (call bctor, (var lo))));
            (apply srec, (lam [_: sb] sb), (lam [q: pos_type] (call split_small, (call pctor, (var q)))), br_f,
                (apply (var ih), (var r)))
        })
    }));
                    (apply prec, (lam [_: pos_type] sb), (call split_small, (decl bin.pos_one)), (expr step(builder, false)),
                        (expr step(builder, true)), (var x))
                });
                (lam [n: ct] (apply crec, mc, cz, cs, (var n)))
            }
        }?;

    // 10. bitlist_all_zero, bitlist_all_one, bitlist_to_pos_opt (only nonzero)
    let bitlist_all_zero = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let two = (two);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (two))
        := (lam [l: bl]
            (apply rec, (lam [_: bl] two), (two_one), (lam [_t: bl, ih: two] (var ih)), (lam [_t: bl, _ih: two] (two_zero)),
                (var l)))
    }?;

    let bitlist_all_one = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let two = (two);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (two))
        := (lam [l: bl]
            (apply rec, (lam [_: bl] two), (two_one), (lam [_t: bl, _ih: two] (two_zero)), (lam [_t: bl, ih: two] (var ih)),
                (var l)))
    }?;

    // bitlist_to_bin : BitList -> BinInt
    let bitlist_to_bin = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let bi = (decl bin.bin_int);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (decl bin.bin_int))
        := (lam [l: bl]
            (apply rec, (lam [_: bl] bi), (decl bin.bin_zero), (lam [_t: bl, ih: bi] (call arith.bin_double, (var ih))),
                (lam [_t: bl, ih: bi] (call arith.bin_odd, (var ih))), (var l)))
    }?;

    // split_bitlist : Count -> BitList -> SplitList (low_n, hi_rest)
    let split_bitlist = define_term! { arena, declarations, |builder|
            let ct = (decl count);
            let bl = (decl bit_list);
            let sl = (decl sl_ty);
            let crec = (decl_level count_rec, 0);
            let brec = (decl_level bit_list_rec, 0);
            let srec = (decl_level sl_rec, 0);
            (arrow (decl count), (decl bit_list), (decl sl_ty))
            := {
                let mc = (lam [_: ct] (arrow bl, sl));
                let cz = (lam [l: bl] (call sl_mk, (decl bit_nil), (var l)));
                let cs = (lam [_k: ct, ih: (arrow bl, sl), l: bl] {
                    let step = (expr |builder: &Builder<'_>, bctor: u32| kernel_term!(builder, (lam [t: bl, _ihb: sl] {
        let br = (lam [lo: bl, hi: bl] (call sl_mk, (call bctor, (var lo)), (var hi)));
        (apply srec, (lam [_: sl] sl), br, (apply (var ih), (var t)))
    })));
                    (apply brec, (lam [_: bl] sl), (call sl_mk, (decl bit_nil), (decl bit_nil)), (expr step(builder, bit_0)),
                        (expr step(builder, bit_1)), (var l))
                });
                (lam [n: ct] (apply crec, mc, cz, cs, (var n)))
            }
        }?;

    // strip_msb : BinPos -> StripMsb (tail_bits, len_minus_1)
    let strip_msb = define_term! { arena, declarations, |builder|
            let pos_type = (decl bin.bin_pos);
            let st = (decl strip_ty);
            let bl = (decl bit_list);
            let ct = (decl count);
            let prec = (decl_level bin.pos_rec, 0);
            let srec = (decl_level strip_rec, 0);
            (arrow (decl bin.bin_pos), (decl strip_ty))
            := (lam [x: pos_type] {
                let step = (expr |builder: &Builder<'_>, bctor: u32| kernel_term!(builder, (lam [_a: pos_type, ih: st] {
        let br = (lam [t: bl, c: ct] (call strip_mk, (call bctor, (var t)), (call count_s, (var c))));
        (apply srec, (lam [_: st] st), br, (var ih))
    })));
                (apply prec, (lam [_: pos_type] st), (call strip_mk, (decl bit_nil), (decl count_z)),
                    (expr step(builder, bit_0)), (expr step(builder, bit_1)), (var x))
            })
        }?;

    // pad_to_bits : Count -> BinPos -> BitList  (LSB-first, pads leading zeros up to n bits)
    let pad_to_bits = define_term! { arena, declarations, |builder|
        let ct = (decl count);
        let pos_type = (decl bin.bin_pos);
        let bl = (decl bit_list);
        let crec = (decl_level count_rec, 0);
        let prec = (decl_level bin.pos_rec, 0);
        (arrow (decl count), (decl bin.bin_pos), (decl bit_list))
        := {
            let zeros = (expr |builder: &Builder<'_>, k: TermHandle| kernel_term!(builder, (apply crec, (lam [_: ct] bl), (decl bit_nil), (lam [_j: ct, ihz: bl] (call bit_0, (var ihz))), k)));
            let mc = (lam [_: ct] (arrow pos_type, bl));
            let cz = (lam [_x: pos_type] (decl bit_nil));
            let cs = (lam [k: ct, ih: (arrow pos_type, bl), x: pos_type] {
                let p1 = (call bit_1, (expr zeros(builder, kernel_term!(builder, (var k)))));
                let p0 = (lam [r: pos_type, _ihp: bl] (call bit_0, (apply (var ih), (var r))));
                let px1 = (lam [r: pos_type, _ihp: bl] (call bit_1, (apply (var ih), (var r))));
                (apply prec, (lam [_: pos_type] bl), p1, p0, px1, (var x))
            });
            (lam [n: ct] (apply crec, mc, cz, cs, (var n)))
        }
    }?;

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

    let bitlist_rem_info = define_term! { arena, declarations, |builder|
            let bl = (decl bit_list);
            let ri = (decl rem_info_ty);
            let two = (two);
            let brec = (decl_level bit_list_rec, 0);
            let rrec = (decl_level ri_rec, 0);
            (arrow (decl bit_list), (decl rem_info_ty))
            := (lam [l: bl] {
                let step = (expr |builder: &Builder<'_>, is_one: bool| kernel_term!(builder, (lam [t: bl, ih: ri] {
        let t_nil = (call ri_mk,
            (expr if is_one {
                                        kernel_term!(builder, (two_one))
                                    } else {
                                        kernel_term!(builder, (two_zero))
                                    }),
            (two_zero));
        let t_nonnil = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [_u: bl, _ihu: ri]
        (expr if is_one {
                                                let mr = kernel_term!(builder, (lam [_: ri] ri));
                                                let br = kernel_term!(builder, (lam [h: two, _s: two] (call ri_mk, (var h), (two_one))));
                                                kernel_term!(builder, (apply rrec, mr, br, (var ih)))
                                            } else {
                                                kernel_term!(builder, (var ih))
                                            }))));
        (apply brec, (lam [_: bl] ri), t_nil, (expr t_nonnil(builder)), (expr t_nonnil(builder)), (var t))
    })));
                (apply brec, (lam [_: bl] ri), (call ri_mk, (two_zero), (two_zero)), (expr step(builder, false)),
                    (expr step(builder, true)), (var l))
            })
        }?;

    let round_up_pos = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let bl = (decl bit_list);
        let ri = (decl rem_info_ty);
        let two = (two);
        let prec = (decl_level bin.pos_rec, 0);
        let rrec = (decl_level ri_rec, 0);
        (arrow (decl bin.bin_pos), (decl bit_list), (decl bin.bin_pos))
        := (lam [q: pos_type, rem: bl] {
            let br = (lam [h: two, s: two] {
                let q_odd = (apply prec, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                    (lam [_: pos_type, _: two] (two_one)), (var q));
                let up = (expr two_and(
                                builder,
                                kernel_term!(builder, (var h)),
                                two_or(builder, kernel_term!(builder, (var s)), q_odd),
                            ));
                (case_two (lam [_: two] pos_type), (var q), (call arith.pos_succ, (var q)), up)
            });
            (apply rrec, (lam [_: ri] pos_type), br, (call bitlist_rem_info, (var rem)))
        })
    }?;

    // 11. ieee_negate, ieee_min, ieee_max
    let ieee_negate = define_term! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let irec = (decl_level ieee.ieee_meaning_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl ieee.ieee_meaning), (decl ieee.ieee_meaning))
        := (lam [x: meaning_type] {
            let c_fin = (lam [q: bi]
                (apply brec, (lam [_: bi] meaning_type), (decl ieee.ieee_neg_zero),
                    (lam [a: pos_type] (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var a)))),
                    (lam [a: pos_type] (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var a)))), (var q)));
            (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan), (decl ieee.ieee_pos_inf),
                (decl ieee.ieee_neg_inf), (call ieee.ieee_finite, (decl bin.bin_zero)), c_fin, (var x))
        })
    }?;

    let ieee_min = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        [x: meaning_type, y: meaning_type]
        => meaning_type
        := (case_two (lam [_: (two)] meaning_type), (var y), (var x), (call ieee.ieee_lt, (var x), (var y)))
    }?;

    let ieee_max = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        [x: meaning_type, y: meaning_type]
        => meaning_type
        := (case_two (lam [_: (two)] meaning_type), (var y), (var x), (call ieee.ieee_lt, (var y), (var x)))
    }?;

    // 12. Exact Binary32 -> Binary64 widening on BinPos magnitudes (`widen_mag_32_to_64`)
    //     and exact IEEE-754 Binary64 -> Binary32 narrowing (`narrow_mag_64_to_32`),
    //     using the carry-free `split_bits 7` + `split_bits 4` encoding so `narrow(widen(p)) = NFin p`
    //     proves purely by BitList/SplitBits identities!
    //
    //     For subnormal `q` (`1 <= k <= 23`, `strip_msb q = MkStrip tail lm1` with `lm1 ∈ 0..=22`):
    //       exp64 = 874 + lm1 (in 874..=896); zero_pad = 52 - lm1 (in 30..=52)
    //       widen_sub_table(lm1, tail) = prepend_zeros(52 - lm1, prepend_bits(tail, 874 + lm1))
    let widen_sub_dispatch = define_term! { arena, declarations, |builder|
        let ct = (decl count);
        let bl = (decl bit_list);
        let pos_type = (decl bin.bin_pos);
        let crec = (decl_level count_rec, 0);
        (arrow (decl count), (decl bit_list), (decl bin.bin_pos))
        := (expr {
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
                let this_case = kernel_term!(builder, (lam [tail: bl] (call prepend_zeros, zpad, (call prepend_bits, (var tail), exp64))));
                if lm1 == 22 {
                    return this_case;
                }
                let mc = kernel_term!(builder, (lam [_: ct] (arrow bl, pos_type)));
                let cs = kernel_term!(builder, (lam [rest: ct, _ih: (arrow bl, pos_type)]
                    (expr build_case(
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
                        kernel_term!(builder, (var rest)),
                    ))));
                kernel_term!(builder, (apply crec, mc, this_case, cs, scrut))
            }
            kernel_term!(builder, (lam [lm1: ct]
                (expr build_case(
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
                    kernel_term!(builder, (var lm1)),
                ))))
        })
    }?;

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

    let widen_mag = define_term! { arena, declarations, |builder|
            let pos_type = (decl bin.bin_pos);
            let sb = (decl split_bits_ty);
            let bl = (decl bit_list);
            let ct = (decl count);
            let st = (decl strip_ty);
            let srec = (decl_level split_bits_rec, 0);
            let strec = (decl_level strip_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            (arrow (decl bin.bin_pos), (decl bin.bin_pos))
            := {
                let bit_count_23 = (expr count_lit(builder, count_z, count_s, 23));
                let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
                let bit_count_7 = (expr count_lit(builder, count_z, count_s, 7));
                let positive_7 = (expr pos_lit(builder, bin, 7));
                let positive_8 = (expr pos_lit(builder, bin, 8));
                (lam [mag: pos_type] {
                    let br_small = (lam [q: pos_type] {
                        let br = (lam [tail: bl, lm1: ct] (call widen_sub_dispatch, (var lm1), (var tail)));
                        (apply strec, (lam [_: st] pos_type), br, (call strip_msb, (var q)))
                    });
                    let br_full = (lam [exp32: pos_type, frac23: bl] {
                        let e_small = (lam [e7: pos_type]
                            (call prepend_zeros, bit_count_29,
                                (call prepend_bits, (var frac23), (call prepend_bits, (call pad_to_bits, bit_count_7, (var e7)), positive_7))));
                        let e_full = (lam [hi_e: pos_type, low7: bl] {
                            let h1 = {
                                let junk = (call prepend_zeros, bit_count_29,
                                    (call prepend_bits, (var frac23),
                                        (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (decl bin.pos_one)))))));
                                (case_two (lam [_: (two)] pos_type),
                                    (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), (call prepend_bits, (var low7), positive_8))),
                                    junk, (call bitlist_all_one, (var low7)))
                            };
                            let h_gt1 = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [r: pos_type, _ih: pos_type] {
        let hi_val = (call ctor, (var r));
        let exp64 = (call prepend_bits, (var low7), (expr shl4(builder, hi_val)));
        (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), exp64))
    })));
                            (apply prec, (lam [_: pos_type] pos_type), h1, (expr h_gt1(builder, bin.pos_x0)),
                                (expr h_gt1(builder, bin.pos_x1)), (var hi_e))
                        });
                        (apply srec, (lam [_: sb] pos_type), e_small, e_full, (call split_bits, bit_count_7, (var exp32)))
                    });
                    (apply srec, (lam [_: sb] pos_type), br_small, br_full, (call split_bits, bit_count_23, (var mag)))
                })
            }
        }?;

    // Helper: subnormal Binary32 narrowing given `shift` (30..=52) and `frac64` (52 bits)
    let narrow_sub = define_theorem! { arena, declarations,
        let bl = (decl bit_list);
        let nr = (decl narrow_ty);
        let pos_type = (decl bin.bin_pos);
        let sb = (decl split_bits_ty);
        let srec = (decl_level split_bits_rec, 0);
        [shift: (decl count)]
        => (arrow (decl bit_list), (decl narrow_ty))
        := (lam [frac64: bl] {
            let br_f = (lam [q: pos_type, rem: bl] (call narrow_fin, (call round_up_pos, (var q), (var rem))));
            (apply srec, (lam [_: sb] nr), (lam [_q: pos_type] (decl narrow_zero)), br_f,
                (call split_bits, (var shift), (call prepend_bits, (var frac64), (decl bin.pos_one))))
        })
    }?;

    // Helper: normal Binary32 narrowing given `exp32` (1..=254) and `frac64` (52 bits)
    let narrow_norm = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let bl = (decl bit_list);
        let nr = (decl narrow_ty);
        let sl = (decl sl_ty);
        let slrec = (decl_level sl_rec, 0);
        (arrow (decl bin.bin_pos), (decl bit_list), (decl narrow_ty))
        := {
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let inf32_mag = (expr pos_lit(builder, bin, 0x7f80_0000));
            (lam [exp32: pos_type, frac64: bl] {
                let br = (lam [rem29: bl, hi23: bl] {
                    let two = (two);
                    let prec = (decl_level bin.pos_rec, 0);
                    let rbr = (lam [h: two, s: two] {
                        let mag32 = (call prepend_bits, (var hi23), (var exp32));
                        let q_odd = (apply prec, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                            (lam [_: pos_type, _: two] (two_one)), mag32);
                        let up = (expr two_and(
                                        builder,
                                        kernel_term!(builder, (var h)),
                                        two_or(builder, kernel_term!(builder, (var s)), q_odd),
                                    ));
                        let cm = (lam [_: two] nr);
                        let inc = (call arith.pos_succ, mag32);
                        (case_two cm, (call narrow_fin, mag32),
                            (case_two cm, (call narrow_fin, inc), (decl narrow_inf), (call bin.pos_eq, inc, inf32_mag)),
                            up)
                    });
                    (apply (decl_level ri_rec, 0), (lam [_: (decl rem_info_ty)] nr), rbr, (call bitlist_rem_info, (var rem29)))
                });
                (apply slrec, (lam [_: sl] nr), br, (call split_bitlist, bit_count_29, (var frac64)))
            })
        }
    }?;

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
    let narrow_sub_6 = define_term! { arena, declarations, |builder|
        let bl = (decl bit_list);
        let nr = (decl narrow_ty);
        let two = (two);
        let brec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (decl bit_list), (decl narrow_ty))
        := (expr {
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
                        let cm = kernel_term!(builder, (lam [_: two] nr));
                        return kernel_term!(builder, (case_two cm, (call narrow_fin, (decl pos_one)), (decl narrow_zero), (call bitlist_all_zero, (var frac64))));
                    }
                    let shift = count_lit(builder, count_z, count_s, 158 - acc);
                    return kernel_term!(builder, (call narrow_sub, shift, (var frac64)));
                }
                let max_val = acc + (128 - (1u32 << depth));
                if max_val < 105 {
                    return kernel_term!(builder, (decl narrow_zero));
                }
                let motive = kernel_term!(builder, (lam [_: bl] nr));
                let cnil = kernel_term!(builder, (decl narrow_zero));
                let c0 = kernel_term!(builder, (lam [t: bl, _ih: nr]
                    (expr build_tree(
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
                        kernel_term!(builder, (var t)),
                    ))));
                let c1 = kernel_term!(builder, (lam [t: bl, _ih: nr]
                    (expr build_tree(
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
                        kernel_term!(builder, (var t)),
                    ))));
                kernel_term!(builder, (apply brec, motive, cnil, c0, c1, scrut))
            }
            kernel_term!(builder, (lam [low7: bl, frac64: bl]
                (expr build_tree(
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
                    kernel_term!(builder, (var low7)),
                ))))
        })
    }?;

    // Helper: split `narrow_mag` into named stages (`narrow_after_7`, `narrow_after_52`)
    // so `narrow_widen_mag` rewrites each `split_bits` result via direct `cong`.
    let narrow_after_7 = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let bl = (decl bit_list);
        let sb = (decl split_bits_ty);
        let nr = (decl narrow_ty);
        let sl = (decl sl_ty);
        let bi = (decl bin.bin_int);
        let two = (two);
        let srec = (decl_level split_bits_rec, 0);
        let slrec = (decl_level sl_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl bin.bin_pos), (decl bit_list), (decl split_bits_ty), (decl narrow_ty))
        := {
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let bit_count_30 = (expr count_lit(builder, count_z, count_s, 30));
            let bit_count_4 = (expr count_lit(builder, count_z, count_s, 4));
            let positive_6 = (expr pos_lit(builder, bin, 6));
            let positive_7 = (expr pos_lit(builder, bin, 7));
            let positive_8 = (expr pos_lit(builder, bin, 8));
            (lam [exp64: pos_type, frac64: bl, s7: sb] {
                let e7_full = (lam [hi64: pos_type, low7: bl] {
                    let h4_small = (lam [hi4: pos_type] {
                        let cm = (lam [_: two] nr);
                        let br7 = (apply brec, (lam [_: bi] nr), (call narrow_sub, bit_count_30, (var frac64)),
                            (lam [e32: pos_type] (call narrow_norm, (var e32), (var frac64))),
                            (lam [_: pos_type] (decl narrow_zero)), (call bitlist_to_bin, (var low7)));
                        let br8 = (case_two cm, (call narrow_norm, (call prepend_bits, (var low7), (decl bin.pos_one)), (var frac64)),
                            (decl narrow_inf), (call bitlist_all_one, (var low7)));
                        let compare_with_eight = (case_two cm, (case_two cm, (decl narrow_inf), (decl narrow_zero), (call bin.pos_lt, (var hi4), positive_6)), br8,
                            (call bin.pos_eq, (var hi4), positive_8));
                        (case_two cm, (case_two cm, compare_with_eight, br7, (call bin.pos_eq, (var hi4), positive_7)),
                            (call narrow_sub_6, (var low7), (var frac64)), (call bin.pos_eq, (var hi4), positive_6))
                    });
                    let h4_full = (lam [top: pos_type, _lo4: bl] {
                        let br = (lam [_rem29: bl, hi23: bl]
                            (call narrow_fin, (call prepend_bits, (var hi23), (call prepend_bits, (var low7), (var top)))));
                        (apply slrec, (lam [_: sl] nr), br, (call split_bitlist, bit_count_29, (var frac64)))
                    });
                    (apply srec, (lam [_: sb] nr), h4_small, h4_full, (call split_bits, bit_count_4, (var hi64)))
                });
                (apply srec, (lam [_: sb] nr), (lam [_q: pos_type] (decl narrow_zero)), e7_full, (var s7))
            })
        }
    }?;

    let narrow_after_52 = define_term! { arena, declarations, |builder|
        let pos_type = (decl bin.bin_pos);
        let bl = (decl bit_list);
        let sb = (decl split_bits_ty);
        let nr = (decl narrow_ty);
        let srec = (decl_level split_bits_rec, 0);
        (arrow (decl split_bits_ty), (decl narrow_ty))
        := {
            let bit_count_7 = (expr count_lit(builder, count_z, count_s, 7));
            (lam [s52: sb] {
                let br_full = (lam [exp64: pos_type, frac64: bl]
                    (call narrow_after_7, (var exp64), (var frac64), (call split_bits, bit_count_7, (var exp64))));
                (apply srec, (lam [_: sb] nr), (lam [_q: pos_type] (decl narrow_zero)), br_full, (var s52))
            })
        }
    }?;

    let narrow_mag = define_term! { arena, declarations, |builder|
        (arrow (decl bin.bin_pos), (decl narrow_ty))
        := {
            let bit_count_52 = (expr count_lit(builder, count_z, count_s, 52));
            (lam [mag: (decl bin.bin_pos)] (call narrow_after_52, (call split_bits, bit_count_52, (var mag))))
        }
    }?;

    // 13. ieee_widen_32_to_64 & ieee_narrow_64_to_32 : IeeeMeaning -> IeeeMeaning
    let ieee_widen_32_to_64 = define_term! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let irec = (decl_level ieee.ieee_meaning_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl ieee.ieee_meaning), (decl ieee.ieee_meaning))
        := (lam [x: meaning_type] {
            let c_fin = (lam [q: bi]
                (apply brec, (lam [_: bi] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)),
                    (lam [a: pos_type]
                        (call ieee.ieee_finite, (call bin.bin_pos_ctor, (call widen_mag, (var a))))),
                    (lam [a: pos_type]
                        (call ieee.ieee_finite, (call bin.bin_neg_ctor, (call widen_mag, (var a))))),
                    (var q)));
            (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan), (decl ieee.ieee_neg_inf),
                (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_zero), c_fin, (var x))
        })
    }?;

    let wrap_narrow_res = define_term! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let nr = (decl narrow_ty);
        let pos_type = (decl bin.bin_pos);
        let two = (two);
        let nrec = (decl_level narrow_rec, 0);
        (arrow (two), (decl narrow_ty), (decl ieee.ieee_meaning))
        := (lam [neg: two, r: nr] {
            let cm = (lam [_: two] meaning_type);
            let cf = (lam [a: pos_type]
                (case_two (lam [_: two] meaning_type), (call ieee.ieee_finite, (call bin.bin_pos_ctor, (var a))),
                    (call ieee.ieee_finite, (call bin.bin_neg_ctor, (var a))), (var neg)));
            (apply nrec, (lam [_: nr] meaning_type),
                (case_two cm, (call ieee.ieee_finite, (decl bin.bin_zero)), (decl ieee.ieee_neg_zero), (var neg)),
                (case_two cm, (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_inf), (var neg)), cf, (var r))
        })
    }?;

    let ieee_narrow_64_to_32 = define_term! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let irec = (decl_level ieee.ieee_meaning_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        (arrow (decl ieee.ieee_meaning), (decl ieee.ieee_meaning))
        := (lam [x: meaning_type] {
            let c_fin = (lam [q: bi]
                (apply brec, (lam [_: bi] meaning_type), (call ieee.ieee_finite, (decl bin.bin_zero)),
                    (lam [a: pos_type] (call wrap_narrow_res, (two_zero), (call narrow_mag, (var a)))),
                    (lam [a: pos_type] (call wrap_narrow_res, (two_one), (call narrow_mag, (var a)))), (var q)));
            (apply irec, (lam [_: meaning_type] meaning_type), (decl ieee.ieee_nan), (decl ieee.ieee_neg_inf),
                (decl ieee.ieee_pos_inf), (decl ieee.ieee_neg_zero), c_fin, (var x))
        })
    }?;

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

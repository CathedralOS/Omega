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
    let bitlist_append_nil = define_theorem! { arena, declarations, |builder|
        let bl = (decl bit_list);
        let brec = (decl_level bit_list_rec, 0);
        [l: bl]
        => (id bl, (call bitlist_append, (var l), (decl bit_nil)), (var l))
        := {
            let step = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [t: bl, ih: (id bl, (call bitlist_append, (var t), (decl bit_nil)), (var t))]
    (cong bl, bl, (lam [_z: bl] (call ctor, (var _z))), (call bitlist_append, (var t), (decl bit_nil)), (var t),
        (var ih)))));
            (apply brec, (lam [l_: bl] (id bl, (call bitlist_append, (var l_), (decl bit_nil)), (var l_))),
                (refl bl, (decl bit_nil)), (expr step(builder, bit_0)), (expr step(builder, bit_1)), (var l))
        }
    }?;

    let count_add_zero_right = define_theorem! { arena, declarations,
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        [n: ct]
        => (id ct, (call count_add, (var n), (decl count_z)), (var n))
        := {
            let cs = (lam [k: ct, ih: (id ct, (call count_add, (var k), (decl count_z)), (var k))]
                (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call count_add, (var k), (decl count_z)), (var k),
                    (var ih)));
            (apply crec, (lam [n_: ct] (id ct, (call count_add, (var n_), (decl count_z)), (var n_))),
                (refl ct, (decl count_z)), cs, (var n))
        }
    }?;

    let narrow_sub_of_zeros = define_term! { arena, declarations, |builder|
        let bl = (decl bit_list);
        let nr = (decl narrow_ty);
        let ct = (decl count);
        let pos_type = (decl bin.bin_pos);
        let sb = (decl split_bits_ty);
        let ri = (decl rem_info_ty);
        let two = (two);
        let srec0 = (decl_level split_bits_rec, 0);
        let rrec0 = (decl_level ri_rec, 0);
        let prec0 = (decl_level bin.pos_rec, 0);
        (pi [zpad: (decl count), tail: bl]
            (id nr, (call narrow_sub, (var zpad), (call bitlist_append, (call bitlist_zeros, (var zpad)), (var tail))),
                (call narrow_fin, (call prepend_bits, (var tail), (decl bin.pos_one)))))
        := (lam [zpad: ct, tail: bl] {
            let zeros = (call bitlist_zeros, (var zpad));
            let frac = (call bitlist_append, zeros, (var tail));
            let prefix_term = (call prepend_bits, (var tail), (decl bin.pos_one));
            let e_sp_add = (call split_bits_prepend_zeros_full, (var zpad), (decl count_z), prefix_term, prefix_term, (decl bit_nil),
                (refl sb, (call split_full, prefix_term, (decl bit_nil))));
            let e_sp_raw = (transport ct,
                (lam [w: ct]
                    (id sb, (call split_bits, (var w), (call prepend_zeros, (var zpad), (shift prefix_term, 0, 1))),
                        (call split_full, (shift prefix_term, 0, 1), (call bitlist_append, (shift zeros, 0, 1), (decl bit_nil))))),
                (call count_add, (var zpad), (decl count_z)), (var zpad),
                (call count_add_zero_right, (var zpad)), e_sp_add);
            let f_ns = (lam [s: sb]
                (apply srec0, (lam [_: sb] nr), (lam [_q: pos_type] (decl narrow_zero)),
                    (lam [qv: pos_type, rem: bl] (call narrow_fin, (call round_up_pos, (var qv), (var rem)))),
                    (var s)));
            let s1 = (cong sb, nr, f_ns, (call split_bits, (var zpad), (call prepend_bits, frac, (decl bin.pos_one))),
                (call split_full, prefix_term, zeros),
                (trans sb, (call split_bits, (var zpad), (call prepend_bits, frac, (decl bin.pos_one))),
                    (call split_bits, (var zpad), (call prepend_zeros, (var zpad), prefix_term)),
                    (call split_full, prefix_term, zeros),
                    (cong pos_type, sb, (lam [_z: pos_type] (call split_bits, (var zpad), (var _z))),
                        (call prepend_bits, frac, (decl bin.pos_one)),
                        (call prepend_zeros, (var zpad), prefix_term),
                        (call prepend_bits_zeros_append, (var zpad), (var tail), (decl bin.pos_one))),
                    (trans sb, (call split_bits, (var zpad), (call prepend_zeros, (var zpad), prefix_term)),
                        (call split_full, prefix_term, (call bitlist_append, zeros, (decl bit_nil))),
                        (call split_full, prefix_term, zeros), e_sp_raw,
                        (cong bl, sb, (lam [_z: bl] (call split_full, (shift prefix_term, 0, 1), (var _z))),
                            (call bitlist_append, zeros, (decl bit_nil)), zeros,
                            (call bitlist_append_nil, zeros)))));
            let f_ru = (lam [r_: ri] {
                let br = (lam [h: two, s: two] {
                    let prefix_under_three_binders = (shift prefix_term, 0, 3);
                    let q_odd = (apply prec0, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                        (lam [_: pos_type, _: two] (two_one)), prefix_under_three_binders);
                    let up = (expr two_and(builder, kernel_term!(builder, (var h)), two_or(builder, kernel_term!(builder, (var s)), q_odd)));
                    (case_two (lam [_: two] pos_type), prefix_under_three_binders, (call arith.pos_succ, prefix_under_three_binders), up)
                });
                (call narrow_fin, (apply rrec0, (lam [_: ri] pos_type), br, (var r_)))
            });
            let s2 = (cong ri, nr, f_ru, (call bitlist_rem_info, zeros), (call ri_mk, (two_zero), (two_zero)),
                (call rem_info_zeros, (var zpad)));
            (trans nr, (call narrow_sub, (var zpad), frac), (call narrow_fin, (call round_up_pos, prefix_term, zeros)),
                (call narrow_fin, prefix_term), s1, s2)
        })
    }?;

    let narrow_sub_roundtrip_case = define_term! { arena, declarations, |builder|
        {
            let ct = (decl count);
            let bl = (decl bit_list);
            let pos_type = (decl bin.bin_pos);
            let nr = (decl narrow_ty);
            let bit_count_52 = (expr count_lit(builder, count_z, count_s, 52));
            (pi [zpad: ct, k: ct, exp64: pos_type, tail: bl]
                (arrow (id ct, (call count_add, (var zpad), (var k)), bit_count_52), (id ct, (call bitlist_len, (var tail)), (var k)),
                    (pi [f: bl]
                        (id nr, (call narrow_after_52, (call split_full, (var exp64), (var f))), (call narrow_sub, (var zpad), (var f)))),
                    (id nr, (call narrow_mag, (call prepend_zeros, (var zpad), (call prepend_bits, (var tail), (var exp64)))),
                        (call narrow_fin, (call prepend_bits, (var tail), (decl bin.pos_one))))))
        }
        := {
            let ct = (decl count);
            let bl = (decl bit_list);
            let pos_type = (decl bin.bin_pos);
            let sb = (decl split_bits_ty);
            let nr = (decl narrow_ty);
            let bit_count_52 = (expr count_lit(builder, count_z, count_s, 52));
            (lam [
                zpad: ct,
                k: ct,
                exp64: pos_type,
                tail: bl,
                hsum: (id ct, (call count_add, (var zpad), (var k)), bit_count_52),
                hlen: (id ct, (call bitlist_len, (var tail)), (var k)),
                hdisp: (pi [f: bl]
                    (id nr, (call narrow_after_52, (call split_full, (var exp64), (var f))), (call narrow_sub, (var zpad), (var f)))),
            ] {
                let pe = (call prepend_bits, (var tail), (var exp64));
                let widened = (call prepend_zeros, (var zpad), pe);
                let frac = (call bitlist_append, (call bitlist_zeros, (var zpad)), (var tail));
                let e_k = (transport ct,
                    (lam [w: ct]
                        (id sb, (call split_bits, (var w), (shift pe, 0, 1)), (call split_full, (var exp64), (var tail)))),
                    (call bitlist_len, (var tail)), (var k), (var hlen),
                    (call split_bits_prepend_exact, (var tail), (var exp64)));
                let e_52 = (transport ct,
                    (lam [w: ct]
                        (id sb, (call split_bits, (var w), (shift widened, 0, 1)), (call split_full, (var exp64), (shift frac, 0, 1)))),
                    (call count_add, (var zpad), (var k)), bit_count_52, (var hsum),
                    (call split_bits_prepend_zeros_full, (var zpad), (var k), pe, (var exp64), (var tail), e_k));
                (trans_chain nr, (call narrow_mag, widened),
                    [(call narrow_after_52, (call split_full, (var exp64), frac)), (cong sb, nr, (decl narrow_after_52), (call split_bits, bit_count_52, widened), (call split_full, (var exp64), frac),
                            e_52)],
                    [(call narrow_sub, (var zpad), frac), (apply (var hdisp), frac)],
                    [(call narrow_fin, (call prepend_bits, (var tail), (decl bin.pos_one))), (call narrow_sub_of_zeros, (var zpad), (var tail))])
            })
        }
    }?;

    let narrow_widen_sub = define_term! { arena, declarations, |builder|
            {
                let ct = (decl count);
                let bl = (decl bit_list);
                let nr = (decl narrow_ty);
                let two = (two);
                let bit_count_23 = (expr count_lit(builder, count_z, count_s, 23));
                (pi [lm1: ct, tail: bl]
                    (arrow (id two, (call count_lt, (var lm1), bit_count_23), (two_one)), (id ct, (call bitlist_len, (var tail)), (var lm1)),
                        (id nr, (call narrow_mag, (call widen_sub_dispatch, (var lm1), (var tail))),
                            (call narrow_fin, (call prepend_bits, (var tail), (decl bin.pos_one))))))
            }
            := (expr {
    let ct = kernel_term!(builder, (decl count));
                let bl = kernel_term!(builder, (decl bit_list));
                let nr = kernel_term!(builder, (decl narrow_ty));
                let two = kernel_term!(builder, (two));
                let crec = kernel_term!(builder, (decl_level count_rec, 0));
                let bit_count_23 = count_lit(builder, count_z, count_s, 23);
                let bit_count_52 = count_lit(builder, count_z, count_s, 52);

                let two_disc_local = |builder: &Builder<'_>, goal: TermHandle, eq: TermHandle| {
                    let zero_bit = kernel_term!(builder, (two_zero));
                    let one_bit = kernel_term!(builder, (two_one));
                    let motive = kernel_term!(builder, (lam [_nd_w: two, _nd_p: (id two, zero_bit, (var _nd_w))]
        (case_two (lam [_nd_b: two] (type_sort 0)), (id two, zero_bit, zero_bit), (shift goal, 0, 2), (var _nd_w))));
                    kernel_term!(builder, (id_eliminate motive, (refl two, zero_bit), one_bit, eq))
                };

                let goal_for = |builder: &Builder<'_>, lm1: TermHandle| {
                    kernel_term!(builder, (pi [tail: bl] {
        let lm1 = (shift lm1, 0, 1);
        (arrow (id two, (call count_lt, lm1, bit_count_23), (two_one)), (id ct, (call bitlist_len, (var tail)), lm1),
            (id nr, (call narrow_mag, (call widen_sub_dispatch, lm1, (var tail))),
                (call narrow_fin, (call prepend_bits, (var tail), (decl bin.pos_one)))))
    }))
                };

                // For a concrete k ∈ 0..=22:
                //   exp64 = 874 + k (concrete!), zpad = 52 - k (concrete!), count_add zpad k = 52 (Refl!)
                let prove_concrete = |builder: &Builder<'_>, count_term: u32| {
                    let k_c = count_lit(builder, count_z, count_s, count_term);
                    let zpad = count_lit(builder, count_z, count_s, 52 - count_term);
                    let exp64 = pos_lit(builder, bin, 874 + u128::from(count_term));
                    kernel_term!(builder, (lam [tail: bl, _hlt: (id two, (two_one), (two_one)), hlen: (id ct, (call bitlist_len, (var tail)), k_c)]
        (call narrow_sub_roundtrip_case, zpad, k_c, exp64, (var tail), (refl ct, bit_count_52), (var hlen),
            (lam [f: bl] (refl nr, (call narrow_sub, zpad, (var f)))))))
                };

                fn build_sub_proof(
                    builder: &Builder<'_>,
                    ct: TermHandle,
                    bl: TermHandle,
                    nr: TermHandle,
                    two: TermHandle,
                    crec: TermHandle,
                    bit_count_23: TermHandle,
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
                                current_term = kernel_term!(builder, (call count_s, current_term));
                            }
                            current_term
                        };
                        return kernel_term!(builder, (lam [tail: bl] {
        let lm1_1 = (shift lm1_term, 0, 1);
        let scrut1 = (shift scrut, 0, 1);
        (lam [hlt: (id two, (call count_lt, scrut1, (decl count_z)), (two_one))] {
            let lm1_2 = (shift lm1_1, 0, 1);
            let scrut2 = (shift scrut1, 0, 1);
            (lam [_hlen: (id ct, (call bitlist_len, (var tail)), lm1_2)] {
                let goal = (id nr, (call narrow_mag, (call widen_sub_dispatch, (shift lm1_2, 0, 1), (var tail))),
                    (call narrow_fin, (call prepend_bits, (var tail), (decl pos_one))));
                let bz = (lam [h0: (id two, (two_zero), (two_one))]
                    (expr two_disc_local(builder, kernel_term!(builder, (shift goal, 0, 1)), kernel_term!(builder, (var h0)))));
                let bs = (lam [
                    j: ct,
                    _ih: (arrow (id two, (call count_lt, (var j), (decl count_z)), (two_one)), (shift goal, 0, 1)),
                    h0: (id two, (two_zero), (two_one)),
                ]
                    (expr two_disc_local(builder, kernel_term!(builder, (shift goal, 0, 3)), kernel_term!(builder, (var h0)))));
                (apply
                    (apply crec,
                        (lam [s_: ct]
                            (arrow (id two, (call count_lt, (var s_), (decl count_z)), (two_one)), (shift goal, 0, 1))),
                        bz, bs, (shift scrut2, 0, 1)),
                    (var hlt))
            })
        })
    }));
                    }
                    let mc = kernel_term!(builder, (lam [r_: ct]
        (expr {
    let mut lm1 = kernel_term!(builder, (var r_));
                        for _ in 0..remaining_count {
                            lm1 = kernel_term!(builder, (call count_s, lm1));
                        }
                        kernel_term!(builder, (pi [tail: bl] {
        let lm1 = (shift lm1, 0, 1);
        (arrow (id two, (call count_lt, lm1, bit_count_23), (two_one)), (id ct, (call bitlist_len, (var tail)), lm1),
            (id nr, (call narrow_mag, (call widen_sub_dispatch, lm1, (var tail))),
                (call narrow_fin, (call prepend_bits, (var tail), (decl pos_one)))))
    }))
    })));
                    let cz = prove_concrete(builder, remaining_count);
                    let cs = kernel_term!(builder, (lam [rest: ct] {
        let ih_ty = (expr {
    let mut lm1 = kernel_term!(builder, (var rest));
                            for _ in 0..remaining_count {
                                lm1 = kernel_term!(builder, (call count_s, lm1));
                            }
                            kernel_term!(builder, (pi [tail: bl] {
        let lm1 = (shift lm1, 0, 1);
        (arrow (id two, (call count_lt, lm1, bit_count_23), (two_one)), (id ct, (call bitlist_len, (var tail)), lm1),
            (id nr, (call narrow_mag, (call widen_sub_dispatch, lm1, (var tail))),
                (call narrow_fin, (call prepend_bits, (var tail), (decl pos_one)))))
    }))
    });
        (lam [_ih: ih_ty]
            (expr build_sub_proof(
                                builder,
                                ct,
                                bl,
                                nr,
                                two,
                                crec,
                                bit_count_23,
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
                                kernel_term!(builder, (var rest)),
                                prove_concrete,
                                two_disc_local,
                            )))
    }));
                    kernel_term!(builder, (apply crec, mc, cz, cs, scrut))
                }

                let _ = goal_for;
                kernel_term!(builder, (lam [lm1: ct]
        (expr build_sub_proof(
                        builder,
                        ct,
                        bl,
                        nr,
                        two,
                        crec,
                        bit_count_23,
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
                        kernel_term!(builder, (var lm1)),
                        &prove_concrete,
                        &two_disc_local,
                    ))))
    })
        }?;

    // (l) `narrow_widen_mag : Π(mag : BinPos). Id NarrowRes (narrow_mag (widen_mag mag)) (NFin mag)`
    let narrow_52_to_7_lemma = define_term! { arena, declarations, |builder|
        {
            let ct = (decl count);
            let bl = (decl bit_list);
            let nr = (decl narrow_ty);
            let bit_count_23 = (expr count_lit(builder, count_z, count_s, 23));
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let bit_count_7 = (expr count_lit(builder, count_z, count_s, 7));
            let zeros29 = (call bitlist_zeros, bit_count_29);
            (pi [exp64: (decl bin.bin_pos), frac23: bl]
                (arrow (id ct, (call bitlist_len, (var frac23)), bit_count_23),
                    (id nr, (call narrow_mag, (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), (var exp64)))),
                        (call narrow_after_7, (var exp64), (call bitlist_append, zeros29, (var frac23)),
                            (call split_bits, bit_count_7, (var exp64))))))
        }
        := {
            let ct = (decl count);
            let bl = (decl bit_list);
            let sb = (decl split_bits_ty);
            let nr = (decl narrow_ty);
            let bit_count_23 = (expr count_lit(builder, count_z, count_s, 23));
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let bit_count_52 = (expr count_lit(builder, count_z, count_s, 52));
            let zeros29 = (call bitlist_zeros, bit_count_29);
            (lam [exp64: (decl bin.bin_pos), frac23: bl, h23: (id ct, (call bitlist_len, (var frac23)), bit_count_23)] {
                let pe = (call prepend_bits, (var frac23), (var exp64));
                let e_23 = (transport ct,
                    (lam [w: ct]
                        (id sb, (call split_bits, (var w), (shift pe, 0, 1)), (call split_full, (var exp64), (var frac23)))),
                    (call bitlist_len, (var frac23)), bit_count_23, (var h23),
                    (call split_bits_prepend_exact, (var frac23), (var exp64)));
                (cong sb, nr, (decl narrow_after_52), (call split_bits, bit_count_52, (call prepend_zeros, bit_count_29, pe)),
                    (call split_full, (var exp64), (call bitlist_append, zeros29, (var frac23))),
                    (call split_bits_prepend_zeros_full, bit_count_29, bit_count_23, pe, (var exp64), (var frac23), e_23))
            })
        }
    }?;

    let narrow_norm_zeros_lemma = define_term! { arena, declarations, |builder|
        {
            let bl = (decl bit_list);
            let nr = (decl narrow_ty);
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let zeros29 = (call bitlist_zeros, bit_count_29);
            (pi [exp32: (decl bin.bin_pos), frac23: bl]
                (id nr, (call narrow_norm, (var exp32), (call bitlist_append, zeros29, (var frac23))),
                    (call narrow_fin, (call prepend_bits, (var frac23), (var exp32)))))
        }
        := {
            let bl = (decl bit_list);
            let pos_type = (decl bin.bin_pos);
            let sl = (decl sl_ty);
            let nr = (decl narrow_ty);
            let ri = (decl rem_info_ty);
            let two = (two);
            let slrec0 = (decl_level sl_rec, 0);
            let rrec0 = (decl_level ri_rec, 0);
            let prec0 = (decl_level bin.pos_rec, 0);
            let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
            let zeros29 = (call bitlist_zeros, bit_count_29);
            let inf32_mag = (expr pos_lit(builder, bin, 0x7f80_0000));
            (lam [exp32: pos_type, frac23: bl] {
                let f64 = (call bitlist_append, zeros29, (var frac23));
                let f_nn = (lam [s: sl] {
                    let br = (lam [rem29: bl, hi23: bl] {
                        let rbr = (lam [h: two, s_: two] {
                            let mag32 = (call prepend_bits, (var hi23), (var exp32));
                            let q_odd = (apply prec0, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                                (lam [_: pos_type, _: two] (two_one)), mag32);
                            let up = (expr two_and(builder, kernel_term!(builder, (var h)), two_or(builder, kernel_term!(builder, (var s_)), q_odd)));
                            let cm = (lam [_: two] nr);
                            let inc = (call arith.pos_succ, mag32);
                            (case_two cm, (call narrow_fin, mag32),
                                (case_two cm, (call narrow_fin, inc), (decl narrow_inf), (call bin.pos_eq, inc, inf32_mag)),
                                up)
                        });
                        (apply rrec0, (lam [_: ri] nr), rbr, (call bitlist_rem_info, (var rem29)))
                    });
                    (apply slrec0, (lam [_: sl] nr), br, (var s))
                });
                let s1 = (cong sl, nr, f_nn, (call split_bitlist, bit_count_29, f64), (call sl_mk, zeros29, (var frac23)),
                    (call split_bitlist_zeros, bit_count_29, (var frac23)));
                let f_ri = (lam [r_: ri] {
                    let rbr = (lam [h: two, s_: two] {
                        let mag32 = (call prepend_bits, (var frac23), (var exp32));
                        let q_odd = (apply prec0, (lam [_: pos_type] two), (two_one), (lam [_: pos_type, _: two] (two_zero)),
                            (lam [_: pos_type, _: two] (two_one)), mag32);
                        let up = (expr two_and(builder, kernel_term!(builder, (var h)), two_or(builder, kernel_term!(builder, (var s_)), q_odd)));
                        let cm = (lam [_: two] nr);
                        let inc = (call arith.pos_succ, mag32);
                        (case_two cm, (call narrow_fin, mag32),
                            (case_two cm, (call narrow_fin, inc), (decl narrow_inf), (call bin.pos_eq, inc, inf32_mag)),
                            up)
                    });
                    (apply rrec0, (lam [_: ri] nr), rbr, (var r_))
                });
                (trans nr, (call narrow_norm, (var exp32), f64), (apply f_ri, (call bitlist_rem_info, zeros29)),
                    (call narrow_fin, (call prepend_bits, (var frac23), (var exp32))), s1,
                    (cong ri, nr, f_ri, (call bitlist_rem_info, zeros29), (call ri_mk, (two_zero), (two_zero)),
                        (call rem_info_zeros, bit_count_29)))
            })
        }
    }?;

    let narrow_widen_mag = define_term! { arena, declarations, |builder|
            let nr = (decl narrow_ty);
            let pos_type = (decl bin.bin_pos);
            let bl = (decl bit_list);
            let ct = (decl count);
            let sb = (decl split_bits_ty);
            let st = (decl strip_ty);
            let sl = (decl sl_ty);
            let bi = (decl bin.bin_int);
            let two = (two);
            let srec0 = (decl_level split_bits_rec, 0);
            let srec1 = (decl_level split_bits_rec, 1);
            let strec0 = (decl_level strip_rec, 0);
            let strec1 = (decl_level strip_rec, 1);
            let slrec0 = (decl_level sl_rec, 0);
            let prec0 = (decl_level bin.pos_rec, 0);
            let brec0 = (decl_level bin.bin_int_rec, 0);
            (pi [mag: (decl bin.bin_pos)]
                (id nr, (call narrow_mag, (call widen_mag, (var mag))), (call narrow_fin, (var mag))))
            := {
                let bit_count_23 = (expr count_lit(builder, count_z, count_s, 23));
                let bit_count_29 = (expr count_lit(builder, count_z, count_s, 29));
                let bit_count_7 = (expr count_lit(builder, count_z, count_s, 7));
                let positive_7 = (expr pos_lit(builder, bin, 7));
                let positive_8 = (expr pos_lit(builder, bin, 8));
                let zeros29 = (call bitlist_zeros, bit_count_29);
                let step_52_to_7 = (expr |builder: &Builder<'_>, exp64: TermHandle, frac23: TermHandle, h23: TermHandle| kernel_term!(builder, (call narrow_52_to_7_lemma, exp64, frac23, h23)));
                let step_narrow_norm = (expr |builder: &Builder<'_>, exp32: TermHandle, frac23: TermHandle| kernel_term!(builder, (call narrow_norm_zeros_lemma, exp32, frac23)));
                let spec_23 = (expr |builder: &Builder<'_>, mag: TermHandle, s: TermHandle| kernel_term!(builder, {
        let br_s = (lam [q: pos_type] {
            let quotient_term = (var q);
            (sigma [_1: (id pos_type, quotient_term, (shift mag, 0, 1))]
                (id two, (call count_lt, (call strip_len, (shift quotient_term, 0, 1)), bit_count_23), (two_one)))
        });
        let br_f = (lam [hi: pos_type, lo: bl] {
            let high_term = (var hi);
            let low_term = (var lo);
            (sigma [_1: (id ct, (call bitlist_len, low_term), bit_count_23)]
                (id pos_type, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1)), (shift mag, 0, 3)))
        });
        (apply srec1, (lam [_: sb] (type_sort 0)), br_s, br_f, s)
    }));
                let spec_7 = (expr |builder: &Builder<'_>, exp32: TermHandle, s: TermHandle| kernel_term!(builder, {
        let br_s = (lam [q: pos_type] {
            let quotient_term = (var q);
            (sigma [_1: (id pos_type, quotient_term, (shift exp32, 0, 1))]
                (id two, (call count_lt, (call strip_len, (shift quotient_term, 0, 1)), bit_count_7), (two_one)))
        });
        let br_f = (lam [hi: pos_type, lo: bl] {
            let high_term = (var hi);
            let low_term = (var lo);
            (sigma [_1: (id ct, (call bitlist_len, low_term), bit_count_7)]
                (id pos_type, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1)), (shift exp32, 0, 3)))
        });
        (apply srec1, (lam [_: sb] (type_sort 0)), br_s, br_f, s)
    }));
                (lam [mag: pos_type] {
                    let mag = (var mag);
                    let ms23 = (lam [s23: sb] {
                        let mag1 = (shift mag, 0, 1);
                        let s23 = (var s23);
                        let w_s23 = {
                            let br_s = (lam [q: pos_type] {
                                let br = (lam [tail: bl, lm1: ct] (call widen_sub_dispatch, (var lm1), (var tail)));
                                (apply strec0, (lam [_: st] pos_type), br, (call strip_msb, (var q)))
                            });
                            let br_f = (lam [exp32: pos_type, frac23: bl] {
                                let e_small = (lam [e7: pos_type]
                                    (call prepend_zeros, bit_count_29,
                                        (call prepend_bits, (var frac23), (call prepend_bits, (call pad_to_bits, bit_count_7, (var e7)), positive_7))));
                                let e_full = (lam [hi_e: pos_type, low7: bl] {
                                    let h1 = {
                                        let junk = (call prepend_zeros, bit_count_29,
                                            (call prepend_bits, (var frac23),
                                                (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (decl bin.pos_one)))))));
                                        (case_two (lam [_: two] pos_type),
                                            (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), (call prepend_bits, (var low7), positive_8))),
                                            junk, (call bitlist_all_one, (var low7)))
                                    };
                                    let h_gt1 = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [r: pos_type, _ih: pos_type] {
        let exp64 = (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (call ctor, (var r))))));
        (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), exp64))
    })));
                                    (apply prec0, (lam [_: pos_type] pos_type), h1, (expr h_gt1(builder, bin.pos_x0)),
                                        (expr h_gt1(builder, bin.pos_x1)), (var hi_e))
                                });
                                (apply srec0, (lam [_: sb] pos_type), e_small, e_full, (call split_bits, bit_count_7, (var exp32)))
                            });
                            (apply srec0, (lam [_: sb] pos_type), br_s, br_f, s23)
                        };
                        (arrow (expr spec_23(builder, mag1, s23)), (id nr, (call narrow_mag, w_s23), (call narrow_fin, mag1)))
                    });
                    let br23_s = (lam [q: pos_type] {
                        let quotient_term = (var q);
                        let h_ty = (sigma [_1: (id pos_type, quotient_term, (var mag))]
                            (id two, (call count_lt, (call strip_len, (shift quotient_term, 0, 1)), bit_count_23), (two_one)));
                        (lam [h23: h_ty] {
                            let mst = (lam [st_: st] {
                                let quotient_term = (var q);
                                let w_st = (apply strec0, (lam [_: st] pos_type), (lam [t: bl, c: ct] (call widen_sub_dispatch, (var c), (var t))),
                                    (var st_));
                                let sl_st = (apply strec0, (lam [_: st] ct), (lam [_t: bl, c: ct] (var c)), (var st_));
                                let sp_st = (apply strec1, (lam [_: st] (type_sort 0)),
                                    (lam [t: bl, c: ct] {
                                        let current_term = (var t);
                                        let quotient_under_two_binders = (shift quotient_term, 0, 2);
                                        (sigma [_1: (id ct, (call bitlist_len, current_term), (var c))]
                                            (id pos_type, (call prepend_bits, (shift current_term, 0, 1), (decl bin.pos_one)), (shift quotient_under_two_binders, 0, 1)))
                                    }),
                                    (var st_));
                                (arrow (id two, (call count_lt, sl_st, bit_count_23), (two_one)), sp_st,
                                    (id nr, (call narrow_mag, w_st), (call narrow_fin, (var mag))))
                            });
                            let br_st = (lam [t: bl, c: ct] {
                                let current_term = (var t);
                                let quotient_term = (var q);
                                let hsp_ty = (sigma [_1: (id ct, (call bitlist_len, current_term), (var c))]
                                    (id pos_type, (call prepend_bits, (shift current_term, 0, 1), (decl bin.pos_one)), (shift quotient_term, 0, 1)));
                                (lam [
                                    hlt: (id two, (call count_lt, (var c), bit_count_23), (two_one)),
                                    hsp: (shift hsp_ty, 0, 1),
                                ] {
                                    let pt1 = (call prepend_bits, (var t), (decl bin.pos_one));
                                    let step_fn = (lam [_z: pos_type] (call narrow_fin, (var _z)));
                                    (trans_chain nr, (call narrow_mag, (call widen_sub_dispatch, (var c), (var t))),
                                        [(call narrow_fin, pt1), (call narrow_widen_sub, (var c), (var t), (var hlt), (fst (var hsp)))],
                                        [(call narrow_fin, (var q)), (cong pos_type, nr, step_fn, pt1, (var q), (snd (var hsp)))],
                                        [(call narrow_fin, (var mag)), (cong pos_type, nr, step_fn, (var q), (var mag), (fst (var h23)))])
                                })
                            });
                            (apply (apply strec0, mst, br_st, (call strip_msb, (var q))), (snd (var h23)), (call strip_msb_spec, (var q)))
                        })
                    });
                    let build_ms7 = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [s7: sb] {
        let exp32 = (var exp32);
        let s7 = (var s7);
        let e_s = (lam [e7: pos_type]
            (call prepend_zeros, bit_count_29,
                (call prepend_bits, (var frac23), (call prepend_bits, (call pad_to_bits, bit_count_7, (var e7)), positive_7))));
        let e_f = (expr bind_lams(builder, &[("hi_e", pos_type), ("low7", bl)], |builder| {
                                let mp = kernel_term!(builder, (lam [_: pos_type] pos_type));
                                let cm = kernel_term!(builder, (lam [_: two] pos_type));
                                let norm = kernel_term!(builder, (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), (call prepend_bits, (var low7), positive_8))));
                                let junk = kernel_term!(builder, (call prepend_zeros, bit_count_29,
        (call prepend_bits, (var frac23),
            (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (decl bin.pos_one))))))));
                                let h1 =
                                    kernel_term!(builder, (case_two cm, norm, junk, (call bitlist_all_one, (var low7))));
                                let h_gt1 = |builder: &Builder<'_>, ctor: u32| {
                                    bind_lams(builder, &[("r", pos_type), ("_ih", pos_type)], |builder| {
                                        let exp64 = kernel_term!(builder, (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (call ctor, (var r)))))));
                                        kernel_term!(builder, (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), exp64)))
                                    })
                                };
                                kernel_term!(builder, (apply prec0, mp, h1, (expr h_gt1(builder, bin.pos_x0)), (expr h_gt1(builder, bin.pos_x1)), (var hi_e)))
                            }));
        (arrow (expr spec_7(builder, exp32, s7)),
            (id nr, (call narrow_mag, (apply srec0, (lam [_: sb] pos_type), e_s, e_f, s7)), (call narrow_fin, (var mag))))
    })));
                    let build_br7_s = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [e7: pos_type] {
        let e7 = (var e7);
        let h7_ty = (sigma [_1: (id pos_type, e7, (var exp32))]
            (id two, (call count_lt, (call strip_len, (shift e7, 0, 1)), bit_count_7), (two_one)));
        (lam [h7: h7_ty] {
            let e7 = (var e7);
            let frac23 = (var frac23);
            let h23 = (var h23);
            let pad7 = (call pad_to_bits, bit_count_7, e7);
            let exp64 = (call prepend_bits, pad7, positive_7);
            let f64 = (call bitlist_append, zeros29, frac23);
            let s1 = (expr step_52_to_7(builder, exp64, frac23, kernel_term!(builder, (fst h23))));
            let e_sp7 = (transport ct,
                (lam [w_: ct]
                    (id sb, (call split_bits, (var w_), (shift exp64, 0, 1)), (call split_full, positive_7, (shift pad7, 0, 1)))),
                (call bitlist_len, pad7), bit_count_7, (call pad_to_bits_len, bit_count_7, e7),
                (call split_bits_prepend_exact, pad7, positive_7));
            let s2 = (cong sb, nr, (lam [s: sb] (call narrow_after_7, (shift exp64, 0, 1), (shift f64, 0, 1), (var s))),
                (call split_bits, bit_count_7, exp64), (call split_full, positive_7, pad7), e_sp7);
            let f_br7 = (lam [z: bi] {
                let f64_1 = (shift f64, 0, 1);
                let bit_count_30 = (expr count_lit(builder, count_z, count_s, 30));
                (apply brec0, (lam [_: bi] nr), (call narrow_sub, bit_count_30, f64_1),
                    (lam [e_: pos_type] (call narrow_norm, (var e_), (shift f64_1, 0, 1))),
                    (lam [_: pos_type] (decl narrow_zero)), (var z))
            });
            let s3 = (cong bi, nr, f_br7, (call bitlist_to_bin, pad7), (call bin.bin_pos_ctor, e7),
                (call bitlist_to_bin_pad, bit_count_7, e7, (snd (var h7))));
            let s4 = (expr step_narrow_norm(builder, e7, frac23));
            let s5 = (cong pos_type, nr, (lam [e_: pos_type] (call narrow_fin, (call prepend_bits, (shift frac23, 0, 1), (var e_)))),
                e7, (var exp32), (fst (var h7)));
            (trans_chain nr, (call narrow_mag, (call prepend_zeros, bit_count_29, (call prepend_bits, frac23, exp64))),
                [(call narrow_after_7, exp64, f64, (call split_bits, bit_count_7, exp64)), s1],
                [(call narrow_after_7, exp64, f64, (call split_full, positive_7, pad7)), s2],
                [(call narrow_norm, e7, f64), s3], [(call narrow_fin, (call prepend_bits, frac23, e7)), s4],
                [(call narrow_fin, (call prepend_bits, frac23, (var exp32))), s5],
                [(call narrow_fin, (var mag)), (cong pos_type, nr, (decl narrow_fin), (call prepend_bits, frac23, (var exp32)), (var mag), (snd h23))])
        })
    })));
                    let prove_junk = (expr |builder: &Builder<'_>, top: TermHandle, h_eq_exp32: TermHandle| kernel_term!(builder, {
        let low7 = (var low7);
        let frac23 = (var frac23);
        let h23 = (var h23);
        let hi64 = (expr shl4(builder, top));
        let exp64 = (call prepend_bits, low7, hi64);
        let f64 = (call bitlist_append, zeros29, frac23);
        let s1 = (expr step_52_to_7(builder, exp64, frac23, kernel_term!(builder, (fst h23))));
        let e_sp7 = (transport ct,
            (lam [w_: ct]
                (id sb, (call split_bits, (var w_), (shift exp64, 0, 1)),
                    (call split_full, (shift hi64, 0, 1), (shift low7, 0, 1)))),
            (call bitlist_len, low7), bit_count_7, (fst (var h7)), (call split_bits_prepend_exact, low7, hi64));
        let s2 = (cong sb, nr, (lam [s: sb] (call narrow_after_7, (shift exp64, 0, 1), (shift f64, 0, 1), (var s))),
            (call split_bits, bit_count_7, exp64), (call split_full, hi64, low7), e_sp7);
        let f_j = (lam [s: sl] {
            let low7_1 = (shift low7, 0, 1);
            let top_1 = (shift top, 0, 1);
            let br = (expr bind_lams(builder, &[("_r", bl), ("hi23", bl)], |builder| {
                                let e32 =
                                    kernel_term!(builder, (call prepend_bits, (shift low7_1, 0, 2), (shift top_1, 0, 2)));
                                kernel_term!(builder, (call narrow_fin, (call prepend_bits, (var hi23), e32)))
                            }));
            (apply slrec0, (lam [_: sl] nr), br, (var s))
        });
        let s3 = (cong sl, nr, f_j, (call split_bitlist, bit_count_29, f64), (call sl_mk, zeros29, frac23),
            (call split_bitlist_zeros, bit_count_29, frac23));
        let e_built = (call prepend_bits, low7, top);
        let s4 = (cong pos_type, nr, (lam [e_: pos_type] (call narrow_fin, (call prepend_bits, (shift frac23, 0, 1), (var e_)))),
            e_built, (var exp32), h_eq_exp32);
        (trans_chain nr, (call narrow_mag, (call prepend_zeros, bit_count_29, (call prepend_bits, frac23, exp64))),
            [(call narrow_after_7, exp64, f64, (call split_bits, bit_count_7, exp64)), s1],
            [(call narrow_after_7, exp64, f64, (call split_full, hi64, low7)), s2],
            [(call narrow_fin, (call prepend_bits, frac23, e_built)), s3],
            [(call narrow_fin, (call prepend_bits, frac23, (var exp32))), s4],
            [(call narrow_fin, (var mag)), (cong pos_type, nr, (decl narrow_fin), (call prepend_bits, frac23, (var exp32)), (var mag), (snd h23))])
    }));
                    let build_br_one_br0 = (expr |builder: &Builder<'_>, ao: TermHandle| kernel_term!(builder, (lam [hao: (id two, ao, (two_zero))] {
        let low7 = (var low7);
        let frac23 = (var frac23);
        let h23 = (var h23);
        let exp64 = (call prepend_bits, low7, positive_8);
        let f64 = (call bitlist_append, zeros29, frac23);
        let s1 = (expr step_52_to_7(builder, exp64, frac23, kernel_term!(builder, (fst h23))));
        let e_sp7 = (transport ct,
            (lam [w_: ct]
                (id sb, (call split_bits, (var w_), (shift exp64, 0, 1)), (call split_full, positive_8, (shift low7, 0, 1)))),
            (call bitlist_len, low7), bit_count_7, (fst (var h7)), (call split_bits_prepend_exact, low7, positive_8));
        let s2 = (cong sb, nr, (lam [s: sb] (call narrow_after_7, (shift exp64, 0, 1), (shift f64, 0, 1), (var s))),
            (call split_bits, bit_count_7, exp64), (call split_full, positive_8, low7), e_sp7);
        let e_built = (call prepend_bits, low7, (decl bin.pos_one));
        let f_b8 = (lam [b_: two]
            (case_two (lam [_: two] nr), (call narrow_norm, (shift e_built, 0, 1), (shift f64, 0, 1)), (decl narrow_inf),
                (var b_)));
        let s4 = (expr step_narrow_norm(builder, e_built, frac23));
        let s5 = (cong pos_type, nr, (lam [e_: pos_type] (call narrow_fin, (call prepend_bits, (shift frac23, 0, 1), (var e_)))),
            e_built, (var exp32), (var heq));
        (trans_chain nr, (call narrow_mag, (call prepend_zeros, bit_count_29, (call prepend_bits, frac23, exp64))),
            [(call narrow_after_7, exp64, f64, (call split_bits, bit_count_7, exp64)), s1],
            [(call narrow_after_7, exp64, f64, (call split_full, positive_8, low7)), s2],
            [(call narrow_norm, e_built, f64), (cong two, nr, f_b8, (call bitlist_all_one, low7), (two_zero), (var hao))],
            [(call narrow_fin, (call prepend_bits, frac23, e_built)), s4],
            [(call narrow_fin, (call prepend_bits, frac23, (var exp32))), s5],
            [(call narrow_fin, (var mag)), (cong pos_type, nr, (decl narrow_fin), (call prepend_bits, frac23, (var exp32)), (var mag), (snd h23))])
    })));
                    let build_br7_f = (expr |builder: &Builder<'_>| kernel_term!(builder, (expr bind_lams(builder, &[("hi_e", pos_type), ("low7", bl)], |builder| {
                            let hi_e = kernel_term!(builder, (var hi_e));
                            let low7 = kernel_term!(builder, (var low7));
                            let exp32 = kernel_term!(builder, (var exp32));
                            let h7_ty = kernel_term!(builder, (sigma [_1: (id ct, (call bitlist_len, low7), bit_count_7)]
        (id pos_type, (call prepend_bits, (shift low7, 0, 1), (shift hi_e, 0, 1)), (shift exp32, 0, 1))));
                            kernel_term!(builder, (lam [h7: h7_ty] {
        let m_hi = (lam [hi_: pos_type] {
            let low7 = (var low7);
            let frac23 = (var frac23);
            let junk = (call prepend_zeros, bit_count_29,
                (call prepend_bits, frac23,
                    (call prepend_bits, low7, (expr shl4(builder, kernel_term!(builder, (decl bin.pos_one)))))));
            let h1 = (case_two (lam [_: two] pos_type),
                (call prepend_zeros, bit_count_29, (call prepend_bits, frac23, (call prepend_bits, low7, positive_8))), junk,
                (call bitlist_all_one, low7));
            let h_gt1 = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (expr bind_lams(builder, &[("r", pos_type), ("_ih", pos_type)], |builder| {
                                            let exp64 = kernel_term!(builder, (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (call ctor, (var r)))))));
                                            kernel_term!(builder, (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), exp64)))
                                        }))));
            let w_hi = (apply prec0, (lam [_: pos_type] pos_type), h1, (expr h_gt1(builder, bin.pos_x0)),
                (expr h_gt1(builder, bin.pos_x1)), (var hi_));
            (arrow (id pos_type, (call prepend_bits, low7, (var hi_)), (var exp32)),
                (id nr, (call narrow_mag, w_hi), (call narrow_fin, (var mag))))
        });
        let br_one = (lam [heq: (id pos_type, (call prepend_bits, (var low7), (decl bin.pos_one)), (var exp32))] {
            let mag = (var mag);
            let ao = (call bitlist_all_one, (var low7));
            let norm_w = (call prepend_zeros, bit_count_29, (call prepend_bits, (var frac23), (call prepend_bits, (var low7), positive_8)));
            let junk_w = (call prepend_zeros, bit_count_29,
                (call prepend_bits, (var frac23),
                    (call prepend_bits, (var low7), (expr shl4(builder, kernel_term!(builder, (decl bin.pos_one)))))));
            let cm = (lam [b_: two]
                (arrow (id two, (shift ao, 0, 1), (var b_)),
                    (id nr,
                        (call narrow_mag, (case_two (lam [_: two] pos_type), (shift norm_w, 0, 1), (shift junk_w, 0, 1), (var b_))),
                        (call narrow_fin, (shift mag, 0, 1)))));
            let br0 = (expr build_br_one_br0(builder, ao));
            let br1 = (lam [_hao: (id two, ao, (two_one))]
                (expr prove_junk(builder, kernel_term!(builder, (decl bin.pos_one)), kernel_term!(builder, (var heq)))));
            (apply (case_two cm, br0, br1, ao), (refl two, ao))
        });
        let br_gt1 = (expr |builder: &Builder<'_>, ctor: u32| kernel_term!(builder, (lam [
        r: pos_type,
        _ih: (apply (shift m_hi, 0, 1), (var r)),
        heq: (id pos_type, (call prepend_bits, (var low7), (call ctor, (var r))), (var exp32)),
    ]
        (expr prove_junk(builder, kernel_term!(builder, (call ctor, (var r))), kernel_term!(builder, (var heq)))))));
        (apply
            (apply prec0, m_hi, br_one, (expr br_gt1(builder, bin.pos_x0)), (expr br_gt1(builder, bin.pos_x1)), (var hi_e)),
            (snd (var h7)))
    }))
                        }))));
                    let br23_f = (expr bind_lams(builder, &[("exp32", pos_type), ("frac23", bl)], |builder| {
                        let exp32 = kernel_term!(builder, (var exp32));
                        let frac23 = kernel_term!(builder, (var frac23));
                        let mag = kernel_term!(builder, (var mag));
                        let h_ty = kernel_term!(builder, (sigma [_1: (id ct, (call bitlist_len, frac23), bit_count_23)]
        (id pos_type, (call prepend_bits, (shift frac23, 0, 1), (shift exp32, 0, 1)), (shift mag, 0, 1))));
                        kernel_term!(builder, (lam [h23: h_ty] {
        let ms7 = (expr build_ms7(builder));
        let br7_s = (expr build_br7_s(builder));
        let br7_f = (expr build_br7_f(builder));
        (apply (apply srec0, ms7, br7_s, br7_f, (call split_bits, bit_count_7, (var exp32))),
            (call split_bits_spec, bit_count_7, (var exp32)))
    }))
                    }));
                    (apply (apply srec0, ms23, br23_s, br23_f, (call split_bits, bit_count_23, mag)), (call split_bits_spec, bit_count_23, mag))
                })
            }
        }?;

    // (m) `ieee_narrow_widen_32 : Π(x : IeeeMeaning). Id IeeeMeaning (ieee_narrow_64_to_32 (ieee_widen_32_to_64 x)) x`
    let ieee_narrow_widen_32 = define_theorem! { arena, declarations,
        let meaning_type = (decl ieee.ieee_meaning);
        let bi = (decl bin.bin_int);
        let pos_type = (decl bin.bin_pos);
        let nr = (decl narrow_ty);
        let irec = (decl_level ieee.ieee_meaning_rec, 0);
        let brec = (decl_level bin.bin_int_rec, 0);
        [x: meaning_type]
        => (id meaning_type, (call ieee_narrow_64_to_32, (call ieee_widen_32_to_64, (var x))), (var x))
        := {
            let c_fin = (lam [q: bi] {
                let mb = (lam [q_: bi] {
                    let value_term = (call ieee.ieee_finite, (var q_));
                    (id meaning_type, (call ieee_narrow_64_to_32, (call ieee_widen_32_to_64, value_term)), value_term)
                });
                let cp = (lam [a: pos_type]
                    (cong nr, meaning_type, (lam [r: nr] (call wrap_narrow_res, (two_zero), (var r))),
                        (call narrow_mag, (call widen_mag, (var a))), (call narrow_fin, (var a)),
                        (call narrow_widen_mag, (var a))));
                let cn = (lam [a: pos_type]
                    (cong nr, meaning_type, (lam [r: nr] (call wrap_narrow_res, (two_one), (var r))),
                        (call narrow_mag, (call widen_mag, (var a))), (call narrow_fin, (var a)),
                        (call narrow_widen_mag, (var a))));
                (apply brec, mb, (refl meaning_type, (call ieee.ieee_finite, (decl bin.bin_zero))), cp, cn, (var q))
            });
            (apply irec,
                (lam [x_: meaning_type]
                    (id meaning_type, (call ieee_narrow_64_to_32, (call ieee_widen_32_to_64, (var x_))), (var x_))),
                (refl meaning_type, (decl ieee.ieee_nan)), (refl meaning_type, (decl ieee.ieee_neg_inf)),
                (refl meaning_type, (decl ieee.ieee_pos_inf)), (refl meaning_type, (decl ieee.ieee_neg_zero)),
                c_fin, (var x))
        }
    }?;

    Some(IeeeNarrowWidenLaw {
        ieee_narrow_widen_32,
    })
}

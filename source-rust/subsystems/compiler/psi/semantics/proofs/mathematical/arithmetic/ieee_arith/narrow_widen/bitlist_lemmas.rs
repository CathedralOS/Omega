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
    let bitlist_len = define_term! { arena, declarations, |builder|
        let bl = (decl bit_list);
        let ct = (decl count);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (decl count))
        := (lam [l: bl] {
            let step = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [_t: bl, ih: ct] (call count_s, (var ih)))));
            (apply rec, (lam [_: bl] ct), (decl count_z), (expr step(builder)), (expr step(builder)), (var l))
        })
    }?;

    // (b) `bitlist_append : BitList -> BitList -> BitList`
    let bitlist_append = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let rec = (decl_level bit_list_rec, 0);
        (arrow (decl bit_list), (decl bit_list), (decl bit_list))
        := (lam [a: bl, y: bl] {
            let c0 = (lam [_t: bl, ih: bl] (call bit_0, (var ih)));
            let c1 = (lam [_t: bl, ih: bl] (call bit_1, (var ih)));
            (apply rec, (lam [_: bl] bl), (var y), c0, c1, (var a))
        })
    }?;

    // (c) `split_bits_prepend_exact` :
    //     Π(lo : BitList) (hi : BinPos). Id SplitBits (split_bits (bitlist_len lo) (prepend_bits lo hi)) (SFull hi lo)
    let split_bits_prepend_exact = define_term! { arena, declarations, |builder|
            let pos_type = (decl bin.bin_pos);
            let sb = (decl split_bits_ty);
            let bl = (decl bit_list);
            let brec = (decl_level bit_list_rec, 0);
            let srec = (decl_level split_bits_rec, 0);
            (pi [lo: (decl bit_list), hi: pos_type]
                (id sb, (call split_bits, (call bitlist_len, (var lo)), (call prepend_bits, (var lo), (var hi))),
                    (call split_full, (var hi), (var lo))))
            := (lam [lo: bl] {
                let motive = (lam [lo_: bl]
                    (pi [hi: pos_type]
                        (id sb, (call split_bits, (call bitlist_len, (var lo_)), (call prepend_bits, (var lo_), (var hi))),
                            (call split_full, (var hi), (var lo_)))));
                let step = (expr |builder: &Builder<'_>, bit1: bool| kernel_term!(builder, {
        let pctor = (expr if bit1 { bin.pos_x1 } else { bin.pos_x0 });
        let bctor = (expr if bit1 { bit_1 } else { bit_0 });
        (lam [t: bl] {
            let ih_ty = (pi [hi: pos_type]
                (id sb, (call split_bits, (call bitlist_len, (var t)), (call prepend_bits, (var t), (var hi))),
                    (call split_full, (var hi), (var t))));
            (lam [ih: ih_ty, hi: pos_type] {
                let step_fn = (lam [s: sb]
                    (apply srec, (lam [_: sb] sb), (lam [q: pos_type] (call split_small, (call pctor, (var q)))),
                        (lam [h: pos_type, l: bl] (call split_full, (var h), (call bctor, (var l)))), (var s)));
                (cong sb, sb, step_fn, (call split_bits, (call bitlist_len, (var t)), (call prepend_bits, (var t), (var hi))),
                    (call split_full, (var hi), (var t)), (apply (var ih), (var hi)))
            })
        })
    }));
                (apply brec, motive, (lam [hi: pos_type] (refl sb, (call split_full, (var hi), (decl bit_nil)))),
                    (expr step(builder, false)), (expr step(builder, true)), (var lo))
            })
        }?;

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
    let bitlist_zeros = define_term! { arena, declarations,
        let ct = (decl count);
        let bl = (decl bit_list);
        let crec = (decl_level count_rec, 0);
        (arrow (decl count), (decl bit_list))
        := (lam [n: ct]
            (apply crec, (lam [_: ct] bl), (decl bit_nil), (lam [_k: ct, ih: bl] (call bit_0, (var ih))), (var n)))
    }?;

    let count_add = define_term! { arena, declarations,
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        (arrow (decl count), (decl count), (decl count))
        := (lam [a: ct, y: ct]
            (apply crec, (lam [_: ct] ct), (var y), (lam [_k: ct, ih: ct] (call count_s, (var ih))), (var a)))
    }?;

    // `split_bits_prepend_zeros_full` :
    //   Π(n k : Count) (x hi : BinPos) (lo : BitList).
    //     Id SplitBits (split_bits k x) (SFull hi lo) ->
    //     Id SplitBits (split_bits (count_add n k) (prepend_zeros n x)) (SFull hi (bitlist_append (bitlist_zeros n) lo))
    let split_bits_prepend_zeros_full = define_term! { arena, declarations, |builder|
            let ct = (decl count);
            let pos_type = (decl bin.bin_pos);
            let bl = (decl bit_list);
            let sb = (decl split_bits_ty);
            let crec = (decl_level count_rec, 0);
            let srec = (decl_level split_bits_rec, 0);
            (pi [n: ct, k: ct, x: pos_type, hi: pos_type, lo: bl]
                (arrow (id sb, (call split_bits, (var k), (var x)), (call split_full, (var hi), (var lo))),
                    (id sb, (call split_bits, (call count_add, (var n), (var k)), (call prepend_zeros, (var n), (var x))),
                        (call split_full, (var hi), (call bitlist_append, (call bitlist_zeros, (var n)), (var lo))))))
            := {
                let tail = (expr |builder: &Builder<'_>, count_arg: TermHandle| kernel_term!(builder, (pi [k: ct, x: pos_type, hi: pos_type, lo: bl] {
        let count_arg = (shift count_arg, 0, 4);
        (arrow (id sb, (call split_bits, (var k), (var x)), (call split_full, (var hi), (var lo))),
            (id sb, (call split_bits, (call count_add, count_arg, (var k)), (call prepend_zeros, count_arg, (var x))),
                (call split_full, (var hi), (call bitlist_append, (call bitlist_zeros, count_arg), (var lo)))))
    })));
                (lam [n: ct] {
                    let motive = (lam [n_: ct] (expr tail(builder, kernel_term!(builder, (var n_)))));
                    let cz = (lam [
                        k: ct,
                        x: pos_type,
                        hi: pos_type,
                        lo: bl,
                        h: (id sb, (call split_bits, (var k), (var x)), (call split_full, (var hi), (var lo))),
                    ]
                        (var h));
                    let cs = (lam [j: ct] {
                        let ih_ty = (expr tail(builder, kernel_term!(builder, (var j))));
                        (lam [
                            ih: ih_ty,
                            k: ct,
                            x: pos_type,
                            hi: pos_type,
                            lo: bl,
                            h: (id sb, (call split_bits, (var k), (var x)), (call split_full, (var hi), (var lo))),
                        ] {
                            let step_fn = (lam [s: sb]
                                (apply srec, (lam [_: sb] sb), (lam [q: pos_type] (call split_small, (call bin.pos_x0, (var q)))),
                                    (lam [h_: pos_type, l_: bl] (call split_full, (var h_), (call bit_0, (var l_)))),
                                    (var s)));
                            (cong sb, sb, step_fn,
                                (call split_bits, (call count_add, (var j), (var k)), (call prepend_zeros, (var j), (var x))),
                                (call split_full, (var hi), (call bitlist_append, (call bitlist_zeros, (var j)), (var lo))),
                                (apply (var ih), (var k), (var x), (var hi), (var lo), (var h)))
                        })
                    });
                    (apply crec, motive, cz, cs, (var n))
                })
            }
        }?;

    // (e) `prepend_bits_append` :
    //     Π(a b : BitList) (hi : BinPos).
    //       Id BinPos (prepend_bits (bitlist_append a b) hi) (prepend_bits a (prepend_bits b hi))
    //     Wait: for `bitlist_zeros n`: `prepend_bits (bitlist_append (bitlist_zeros n) lo) hi = prepend_zeros n (prepend_bits lo hi)`!
    let prepend_bits_zeros_append = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let pos_type = (decl bin.bin_pos);
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        (pi [n: (decl count), lo: bl, hi: pos_type]
            (id pos_type, (call prepend_bits, (call bitlist_append, (call bitlist_zeros, (var n)), (var lo)), (var hi)),
                (call prepend_zeros, (var n), (call prepend_bits, (var lo), (var hi)))))
        := (lam [n: ct] {
            let motive = (lam [n_: ct]
                (pi [lo: bl, hi: pos_type]
                    (id pos_type, (call prepend_bits, (call bitlist_append, (call bitlist_zeros, (var n_)), (var lo)), (var hi)),
                        (call prepend_zeros, (var n_), (call prepend_bits, (var lo), (var hi))))));
            let cz = (lam [lo: bl, hi: pos_type] (refl pos_type, (call prepend_bits, (var lo), (var hi))));
            let cs = (lam [j: ct] {
                let ih_ty = (pi [lo: bl, hi: pos_type]
                    (id pos_type, (call prepend_bits, (call bitlist_append, (call bitlist_zeros, (var j)), (var lo)), (var hi)),
                        (call prepend_zeros, (var j), (call prepend_bits, (var lo), (var hi)))));
                (lam [ih: ih_ty, lo: bl, hi: pos_type]
                    (cong pos_type, pos_type, (lam [_z: pos_type] (call bin.pos_x0, (var _z))),
                        (call prepend_bits, (call bitlist_append, (call bitlist_zeros, (var j)), (var lo)), (var hi)),
                        (call prepend_zeros, (var j), (call prepend_bits, (var lo), (var hi))),
                        (apply (var ih), (var lo), (var hi))))
            });
            (apply crec, motive, cz, cs, (var n))
        })
    }?;

    // (f) `split_bitlist_zeros` :
    //     Π(n : Count) (lo : BitList).
    //       Id SplitList (split_bitlist n (bitlist_append (bitlist_zeros n) lo)) (MkSL (bitlist_zeros n) lo)
    let split_bitlist_zeros = define_term! { arena, declarations,
        let bl = (decl bit_list);
        let sl = (decl sl_ty);
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        let srec = (decl_level sl_rec, 0);
        (pi [n: (decl count), lo: bl]
            (id sl, (call split_bitlist, (var n), (call bitlist_append, (call bitlist_zeros, (var n)), (var lo))),
                (call sl_mk, (call bitlist_zeros, (var n)), (var lo))))
        := (lam [n: ct] {
            let motive = (lam [n_: ct]
                (pi [lo: bl]
                    (id sl, (call split_bitlist, (var n_), (call bitlist_append, (call bitlist_zeros, (var n_)), (var lo))),
                        (call sl_mk, (call bitlist_zeros, (var n_)), (var lo)))));
            let cs = (lam [j: ct] {
                let ih_ty = (pi [lo: bl]
                    (id sl, (call split_bitlist, (var j), (call bitlist_append, (call bitlist_zeros, (var j)), (var lo))),
                        (call sl_mk, (call bitlist_zeros, (var j)), (var lo))));
                (lam [ih: ih_ty, lo: bl] {
                    let step_fn = (lam [s: sl]
                        (apply srec, (lam [_: sl] sl), (lam [l: bl, h: bl] (call sl_mk, (call bit_0, (var l)), (var h))), (var s)));
                    (cong sl, sl, step_fn,
                        (call split_bitlist, (var j), (call bitlist_append, (call bitlist_zeros, (var j)), (var lo))),
                        (call sl_mk, (call bitlist_zeros, (var j)), (var lo)), (apply (var ih), (var lo)))
                })
            });
            (apply crec, motive, (lam [lo: bl] (refl sl, (call sl_mk, (decl bit_nil), (var lo)))), cs, (var n))
        })
    }?;

    // (g) `split_bits_spec` :
    //     Π(n : Count) (x : BinPos).
    //       match split_bits n x with
    //       | SSmall q => Id BinPos q x
    //       | SFull hi lo => Σ(_ : Id Count (bitlist_len lo) n). Id BinPos (prepend_bits lo hi) x
    //     Plus for `SSmall q`: `strip_msb q` satisfies `len(tail) == lm1`, `lm1 < n`, `prepend_bits tail POne = q`!
    //     Actually even simpler: prove `strip_msb_spec` AND `split_bits_spec` cleanly in 2 tiny lemmas!
    let strip_msb_spec = define_term! { arena, declarations, |builder|
            let pos_type = (decl bin.bin_pos);
            let bl = (decl bit_list);
            let ct = (decl count);
            let st = (decl strip_ty);
            let srec = (decl_level strip_rec, 1);
            let prec = (decl_level bin.pos_rec, 0);
            let srec0 = (decl_level strip_rec, 0);
            let srec1 = (decl_level strip_rec, 1);
            (pi [q: pos_type] {
                let prefix_term = (var q);
                let br = (lam [t: bl, c: ct] {
                    let tail_term = (var t);
                    let q2 = (shift prefix_term, 0, 2);
                    (sigma [_1: (id ct, (call bitlist_len, tail_term), (var c))]
                        (id pos_type, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one)), (shift q2, 0, 1)))
                });
                (apply srec, (lam [_: st] (type_sort 0)), br, (call strip_msb, prefix_term))
            })
            := {
                let spec_ty = (expr |builder: &Builder<'_>, prefix_term: TermHandle| kernel_term!(builder, {
        let br = (lam [t: bl, c: ct] {
            let tail_term = (var t);
            let q2 = (shift prefix_term, 0, 2);
            (sigma [_1: (id ct, (call bitlist_len, tail_term), (var c))]
                (id pos_type, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one)), (shift q2, 0, 1)))
        });
        (apply srec1, (lam [_: st] (type_sort 0)), br, (call strip_msb, prefix_term))
    }));
                (lam [q: pos_type] {
                    let mp = (lam [q_: pos_type] (expr spec_ty(builder, kernel_term!(builder, (var q_)))));
                    let c1 = (ascribe (expr spec_ty(builder, kernel_term!(builder, (decl bin.pos_one)))),
                        (pair (refl ct, (decl count_z)), (refl pos_type, (decl bin.pos_one))));
                    let step = (expr |builder: &Builder<'_>, bit1: bool| kernel_term!(builder, {
        let pctor = (expr if bit1 { bin.pos_x1 } else { bin.pos_x0 });
        let bctor = (expr if bit1 { bit_1 } else { bit_0 });
        (lam [r: pos_type] {
            let ih_ty = (expr spec_ty(builder, kernel_term!(builder, (var r))));
            (lam [ih: ih_ty] {
                let rest_term = (var r);
                let ms = (lam [s_: st] {
                    let r1 = (shift rest_term, 0, 1);
                    let in_spec = {
                        let lambda_term_1 = (lam [t: bl, c: ct] {
                            let tail_term = (var t);
                            let shifted_term_3 = (shift r1, 0, 2);
                            (sigma [_1: (id ct, (call bitlist_len, tail_term), (var c))]
                                (id pos_type, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one)), (shift shifted_term_3, 0, 1)))
                        });
                        (apply srec1, (lam [_: st] (type_sort 0)), lambda_term_1, (var s_))
                    };
                    let out_s = {
                        let br0 = (lam [t: bl, c: ct] (call strip_mk, (call bctor, (var t)), (call count_s, (var c))));
                        (apply srec0, (lam [_: st] st), br0, (var s_))
                    };
                    let out_spec = {
                        let lambda_term_1 = (lam [t: bl, c: ct] {
                            let tail_term = (var t);
                            let xr = (call pctor, (shift r1, 0, 2));
                            (sigma [_1: (id ct, (call bitlist_len, tail_term), (var c))]
                                (id pos_type, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one)), (shift xr, 0, 1)))
                        });
                        (apply srec1, (lam [_: st] (type_sort 0)), lambda_term_1, out_s)
                    };
                    (arrow in_spec, out_spec)
                });
                let br = (lam [t: bl, c: ct] {
                    let tail_term = (var t);
                    let rest_term = (var r);
                    let in_ty = (sigma [_1: (id ct, (call bitlist_len, tail_term), (var c))]
                        (id pos_type, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one)), (shift rest_term, 0, 1)));
                    (lam [h: in_ty] {
                        let tail_term = (var t);
                        let rest_term = (var r);
                        let p2 = (cong pos_type, pos_type, (lam [_z: pos_type] (call pctor, (var _z))),
                            (call prepend_bits, tail_term, (decl bin.pos_one)), rest_term, (snd (var h)));
                        let out_type = (sigma [_1: (id ct, (call count_s, (call bitlist_len, tail_term)), (call count_s, (var c)))]
                            (id pos_type, (call pctor, (call prepend_bits, (shift tail_term, 0, 1), (decl bin.pos_one))),
                                (call pctor, (shift rest_term, 0, 1))));
                        (ascribe out_type,
                            (pair
                                (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call bitlist_len, tail_term), (var c), (fst (var h))),
                                p2))
                    })
                });
                (apply (apply srec0, ms, br, (call strip_msb, rest_term)), (var ih))
            })
        })
    }));
                    (apply prec, mp, c1, (expr step(builder, false)), (expr step(builder, true)), (var q))
                })
            }
        }?;

    // (h) `count_lt : Count -> Count -> Two` + `split_bits_spec`:
    //     For `split_bits n x`:
    //     - `SSmall q` => `(Id BinPos q x) × (count_lt (strip_len q) n = One)`
    //     - `SFull hi lo` => `(Id Count (bitlist_len lo) n) × (Id BinPos (prepend_bits lo hi) x)`
    let count_lt = define_term! { arena, declarations,
        let ct = (decl count);
        let two = (two);
        let crec = (decl_level count_rec, 0);
        (arrow (decl count), (decl count), (two))
        := {
            let ma = (lam [_: ct] (arrow ct, two));
            let mb = (lam [_: ct] two);
            let cz = (lam [y: ct] (apply crec, mb, (two_zero), (lam [_j: ct, _ih: two] (two_one)), (var y)));
            let cs = (lam [_i: ct, ih: (arrow ct, two), y: ct]
                (apply crec, mb, (two_zero), (lam [j: ct, _ihy: two] (apply (var ih), (var j))), (var y)));
            (lam [x: ct] (apply crec, ma, cz, cs, (var x)))
        }
    }?;

    let strip_len = define_theorem! { arena, declarations,
        let ct = (decl count);
        let bl = (decl bit_list);
        let st = (decl strip_ty);
        let srec = (decl_level strip_rec, 0);
        [q: (decl bin.bin_pos)]
        => (decl count)
        := {
            let br = (lam [_t: bl, c: ct] (var c));
            (apply srec, (lam [_: st] ct), br, (call strip_msb, (var q)))
        }
    }?;

    let split_bits_spec = define_term! { arena, declarations, |builder|
            let ct = (decl count);
            let pos_type = (decl bin.bin_pos);
            let bl = (decl bit_list);
            let sb = (decl split_bits_ty);
            let two = (two);
            let srec1 = (decl_level split_bits_rec, 1);
            let st = (decl strip_ty);
            let crec = (decl_level count_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            let srec0 = (decl_level split_bits_rec, 0);
            let strec0 = (decl_level strip_rec, 0);
            (pi [n: ct, x: pos_type] {
                let count_arg = (var n);
                let value_term = (var x);
                let br_s = (lam [q: pos_type] {
                    let prefix_term = (var q);
                    let n1 = (shift count_arg, 0, 1);
                    (sigma [_1: (id pos_type, prefix_term, (shift value_term, 0, 1))]
                        (id two, (call count_lt, (call strip_len, (shift prefix_term, 0, 1)), (shift n1, 0, 1)), (two_one)))
                });
                let br_f = (lam [hi: pos_type, lo: bl] {
                    let high_term = (var hi);
                    let low_term = (var lo);
                    let x2 = (shift value_term, 0, 2);
                    (sigma [_1: (id ct, (call bitlist_len, low_term), (shift count_arg, 0, 2))]
                        (id pos_type, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1)), (shift x2, 0, 1)))
                });
                (apply srec1, (lam [_: sb] (type_sort 0)), br_s, br_f, (call split_bits, count_arg, value_term))
            })
            := {
                let spec_of = (expr |builder: &Builder<'_>, count_arg: TermHandle, value_term: TermHandle, s: TermHandle| kernel_term!(builder, {
        let br_s = (lam [q: pos_type] {
            let prefix_term = (var q);
            let n1 = (shift count_arg, 0, 1);
            (sigma [_1: (id pos_type, prefix_term, (shift value_term, 0, 1))]
                (id two, (call count_lt, (call strip_len, (shift prefix_term, 0, 1)), (shift n1, 0, 1)), (two_one)))
        });
        let br_f = (lam [hi: pos_type, lo: bl] {
            let high_term = (var hi);
            let low_term = (var lo);
            let x2 = (shift value_term, 0, 2);
            (sigma [_1: (id ct, (call bitlist_len, low_term), (shift count_arg, 0, 2))]
                (id pos_type, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1)), (shift x2, 0, 1)))
        });
        (apply srec1, (lam [_: sb] (type_sort 0)), br_s, br_f, s)
    }));
                (lam [n: ct] {
                    let mc = (lam [n_: ct]
                        (pi [x: pos_type] {
                            let count_arg = (var n_);
                            let value_term = (var x);
                            (expr spec_of(builder, count_arg, value_term, kernel_term!(builder, (call split_bits, count_arg, value_term))))
                        }));
                    let cz = (lam [x: pos_type] {
                        let value_term = (var x);
                        (ascribe
                            (sigma [_1: (id ct, (decl count_z), (decl count_z))]
                                (id pos_type, (shift value_term, 0, 1), (shift value_term, 0, 1))),
                            (pair (refl ct, (decl count_z)), (refl pos_type, value_term)))
                    });
                    let cs = (lam [k: ct] {
                        let ih_ty = (pi [x: pos_type] {
                            let remaining_count = (var k);
                            let value_term = (var x);
                            (expr spec_of(builder, remaining_count, value_term, kernel_term!(builder, (call split_bits, remaining_count, value_term))))
                        });
                        (lam [ih: ih_ty, x: pos_type] {
                            let mp = (lam [x_: pos_type] {
                                let sn = (call count_s, (var k));
                                let value_term = (var x_);
                                (expr spec_of(builder, sn, value_term, kernel_term!(builder, (call split_bits, sn, value_term))))
                            });
                            let p1 = {
                                let ty = (sigma [_1: (id pos_type, (decl bin.pos_one), (decl bin.pos_one))]
                                    (id two, (call count_lt, (decl count_z), (call count_s, (var k))), (two_one)));
                                (ascribe ty, (pair (refl pos_type, (decl bin.pos_one)), (refl two, (two_one))))
                            };
                            let step = (expr |builder: &Builder<'_>, bit1: bool| kernel_term!(builder, {
        let pctor = (expr if bit1 { bin.pos_x1 } else { bin.pos_x0 });
        let bctor = (expr if bit1 { bit_1 } else { bit_0 });
        (lam [r: pos_type] {
            let _ihp_ty = (expr spec_of(
                                            builder,
                                            kernel_term!(builder, (call count_s, (var k))),
                                            kernel_term!(builder, (var r)),
                                            kernel_term!(builder, (call split_bits, (call count_s, (var k)), (var r))),
                                        ));
            (lam [_ihp: _ihp_ty] {
                let ms = (lam [s_: sb] {
                    let remaining_count = (var k);
                    let rest_term = (var r);
                    let s_ = (var s_);
                    let mapped = (apply srec0, (lam [_: sb] sb), (lam [q: pos_type] (call split_small, (call pctor, (var q)))),
                        (lam [hi: pos_type, lo: bl] (call split_full, (var hi), (call bctor, (var lo)))), s_);
                    (arrow (expr spec_of(builder, remaining_count, rest_term, s_)),
                        (expr spec_of(
                                                        builder,
                                                        kernel_term!(builder, (call count_s, remaining_count)),
                                                        kernel_term!(builder, (call pctor, rest_term)),
                                                        mapped,
                                                    )))
                });
                let br_s = (lam [q: pos_type] {
                    let prefix_term = (var q);
                    let remaining_count = (var k);
                    let in_ty = (sigma [_1: (id pos_type, prefix_term, (var r))]
                        (id two, (call count_lt, (call strip_len, (shift prefix_term, 0, 1)), (shift remaining_count, 0, 1)), (two_one)));
                    (lam [h: in_ty] {
                        let prefix_term = (var q);
                        let remaining_count = (var k);
                        let sl_eq = {
                            let mst = (lam [st_: st] {
                                let left_term = (apply strec0, (lam [_: st] ct), (lam [_t: bl, c: ct] (var c)),
                                    (apply strec0, (lam [_: st] st),
                                        (lam [t: bl, c: ct]
                                            (call strip_mk, (call bctor, (var t)), (call count_s, (var c)))),
                                        (var st_)));
                                let right_term = (call count_s, (apply strec0, (lam [_: st] ct), (lam [_t: bl, c: ct] (var c)), (var st_)));
                                (id ct, left_term, right_term)
                            });
                            (apply strec0, mst, (lam [_t: bl, c: ct] (refl ct, (call count_s, (var c)))), (call strip_msb, prefix_term))
                        };
                        let p2 = (transport ct, (lam [w: ct] (id two, (call count_lt, (var w), (call count_s, (var k))), (two_one))),
                            (call count_s, (call strip_len, prefix_term)),
                            (call strip_len, (call pctor, prefix_term)),
                            (sym ct, (call strip_len, (call pctor, prefix_term)), (call count_s, (call strip_len, prefix_term)), sl_eq),
                            (snd (var h)));
                        let out_type = (sigma [_1: (id pos_type, (call pctor, prefix_term), (call pctor, (var r)))]
                            (id two,
                                (call count_lt, (call strip_len, (call pctor, (shift prefix_term, 0, 1))),
                                    (call count_s, (shift remaining_count, 0, 1))),
                                (two_one)));
                        (ascribe out_type,
                            (pair
                                (cong pos_type, pos_type, (lam [_z: pos_type] (call pctor, (var _z))), prefix_term, (var r), (fst (var h))),
                                p2))
                    })
                });
                let br_f = (lam [hi: pos_type, lo: bl] {
                    let high_term = (var hi);
                    let low_term = (var lo);
                    let rest_term = (var r);
                    let in_ty = (sigma [_1: (id ct, (call bitlist_len, low_term), (var k))]
                        (id pos_type, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1)), (shift rest_term, 0, 1)));
                    (lam [h: in_ty] {
                        let high_term = (var hi);
                        let low_term = (var lo);
                        let rest_term = (var r);
                        let p2 = (cong pos_type, pos_type, (lam [_z: pos_type] (call pctor, (var _z))), (call prepend_bits, low_term, high_term),
                            rest_term, (snd (var h)));
                        let out_type = (sigma [_1: (id ct, (call count_s, (call bitlist_len, low_term)), (call count_s, (var k)))]
                            (id pos_type, (call pctor, (call prepend_bits, (shift low_term, 0, 1), (shift high_term, 0, 1))),
                                (call pctor, (shift rest_term, 0, 1))));
                        (ascribe out_type,
                            (pair
                                (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call bitlist_len, low_term), (var k), (fst (var h))),
                                p2))
                    })
                });
                (apply (apply srec0, ms, br_s, br_f, (call split_bits, (var k), (var r))), (apply (var ih), (var r)))
            })
        })
    }));
                            (apply prec, mp, p1, (expr step(builder, false)), (expr step(builder, true)), (var x))
                        })
                    });
                    (apply crec, mc, cz, cs, (var n))
                })
            }
        }?;

    // (i) `bitlist_to_bin_pad_to_bits` :
    //     For `e7` with `strip_len e7 < 7`, `bitlist_to_bin (pad_to_bits 7 e7) = BPos e7`!
    //     Proved by a 10-line induction on `n`:
    //     `Π(n : Count) (q : BinPos). count_lt (strip_len q) n = One -> Id BinInt (bitlist_to_bin (pad_to_bits n q)) (BPos q)`
    let bitlist_to_bin_zeros = define_term! { arena, declarations,
        let bi = (decl bin.bin_int);
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        (pi [n: (decl count)]
            (id bi, (call bitlist_to_bin, (call bitlist_zeros, (var n))), (decl bin.bin_zero)))
        := (lam [n: ct] {
            let cs = (lam [j: ct, ih: (id bi, (call bitlist_to_bin, (call bitlist_zeros, (var j))), (decl bin.bin_zero))]
                (cong bi, bi, (lam [_z: bi] (call arith.bin_double, (var _z))),
                    (call bitlist_to_bin, (call bitlist_zeros, (var j))), (decl bin.bin_zero), (var ih)));
            (apply crec,
                (lam [n_: ct]
                    (id bi, (call bitlist_to_bin, (call bitlist_zeros, (var n_))), (decl bin.bin_zero))),
                (refl bi, (decl bin.bin_zero)), cs, (var n))
        })
    }?;

    let zeros_len = define_theorem! { arena, declarations,
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        [n: ct]
        => (id ct, (call bitlist_len, (call bitlist_zeros, (var n))), (var n))
        := {
            let cs = (lam [j: ct, ih: (id ct, (call bitlist_len, (call bitlist_zeros, (var j))), (var j))]
                (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call bitlist_len, (call bitlist_zeros, (var j))),
                    (var j), (var ih)));
            (apply crec, (lam [n_: ct] (id ct, (call bitlist_len, (call bitlist_zeros, (var n_))), (var n_))),
                (refl ct, (decl count_z)), cs, (var n))
        }
    }?;

    let pad_to_bits_len = define_theorem! { arena, declarations, |builder|
            let ct = (decl count);
            let pos_type = (decl bin.bin_pos);
            let crec = (decl_level count_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            [n: ct]
            => (pi [q: pos_type] (id ct, (call bitlist_len, (call pad_to_bits, (var n), (var q))), (var n)))
            := {
                let cs = (lam [
                    k: ct,
                    ih: (pi [q: pos_type] (id ct, (call bitlist_len, (call pad_to_bits, (var k), (var q))), (var k))),
                    q: pos_type,
                ] {
                    let mp = (lam [q_: pos_type]
                        (id ct, (call bitlist_len, (call pad_to_bits, (call count_s, (var k)), (var q_))), (call count_s, (var k))));
                    let p1 = (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call bitlist_len, (call bitlist_zeros, (var k))),
                        (var k), (call zeros_len, (var k)));
                    let step = (expr |builder: &Builder<'_>| kernel_term!(builder, (lam [
        r: pos_type,
        _ihp: (id ct, (call bitlist_len, (call pad_to_bits, (call count_s, (var k)), (var r))), (call count_s, (var k))),
    ]
        (cong ct, ct, (lam [_z: ct] (call count_s, (var _z))), (call bitlist_len, (call pad_to_bits, (var k), (var r))),
            (var k), (apply (var ih), (var r))))));
                    (apply prec, mp, p1, (expr step(builder)), (expr step(builder)), (var q))
                });
                (apply crec,
                    (lam [n_: ct]
                        (pi [q: pos_type]
                            (id ct, (call bitlist_len, (call pad_to_bits, (var n_), (var q))), (var n_)))),
                    (lam [_q: pos_type] (refl ct, (decl count_z))), cs, (var n))
            }
        }?;

    let bitlist_to_bin_pad = define_term! { arena, declarations, |builder|
            let pos_type = (decl bin.bin_pos);
            let bi = (decl bin.bin_int);
            let two = (two);
            let ct = (decl count);
            let bl = (decl bit_list);
            let st = (decl strip_ty);
            let crec = (decl_level count_rec, 0);
            let prec = (decl_level bin.pos_rec, 0);
            let strec0 = (decl_level strip_rec, 0);
            (pi [n: (decl count), q: pos_type]
                (arrow (id two, (call count_lt, (call strip_len, (var q)), (var n)), (two_one)),
                    (id bi, (call bitlist_to_bin, (call pad_to_bits, (var n), (var q))), (call bin.bin_pos_ctor, (var q)))))
            := {
                let two_disc_local = (expr |builder: &Builder<'_>, goal: TermHandle, eq: TermHandle| kernel_term!(builder, {
        let zero_bit = (two_zero);
        let motive = (lam [_d_w: two, _d_p: (id two, zero_bit, (var _d_w))]
            (case_two (lam [_d_b: two] (type_sort 0)), (id two, zero_bit, zero_bit), (shift goal, 0, 2), (var _d_w)));
        (id_eliminate motive, (refl two, zero_bit), (two_one), eq)
    }));
                (lam [n: ct] {
                    let motive = (lam [n_: ct]
                        (pi [q: pos_type]
                            (arrow (id two, (call count_lt, (call strip_len, (var q)), (var n_)), (two_one)),
                                (id bi, (call bitlist_to_bin, (call pad_to_bits, (var n_), (var q))), (call bin.bin_pos_ctor, (var q))))));
                    let cz = (lam [
                        q: pos_type,
                        h: (id two, (call count_lt, (call strip_len, (var q)), (decl count_z)), (two_one)),
                    ] {
                        let prefix_term = (var q);
                        let mc = (lam [c_: ct] {
                            let q1 = (shift prefix_term, 0, 1);
                            (arrow (id two, (call count_lt, (var c_), (decl count_z)), (two_one)),
                                (id bi, (call bitlist_to_bin, (call pad_to_bits, (decl count_z), q1)), (call bin.bin_pos_ctor, q1)))
                        });
                        let br0 = (lam [h0: (id two, (two_zero), (two_one))] {
                            let prefix_term = (var q);
                            (expr two_disc_local(
                                    builder,
                                    kernel_term!(builder, (id bi, (decl bin.bin_zero), (call bin.bin_pos_ctor, prefix_term))),
                                    kernel_term!(builder, (var h0)),
                                ))
                        });
                        let brs = (lam [_j: ct] {
                            let ih_ty = (arrow (id two, (call count_lt, (var _j), (decl count_z)), (two_one)),
                                (id bi, (decl bin.bin_zero), (call bin.bin_pos_ctor, (var q))));
                            (lam [_ihc: ih_ty, h0: (id two, (two_zero), (two_one))] {
                                let prefix_term = (var q);
                                (expr two_disc_local(
                                            builder,
                                            kernel_term!(builder, (id bi, (decl bin.bin_zero), (call bin.bin_pos_ctor, prefix_term))),
                                            kernel_term!(builder, (var h0)),
                                        ))
                            })
                        });
                        (apply (apply crec, mc, br0, brs, (call strip_len, prefix_term)), (var h))
                    });
                    let cs = (lam [k: ct] {
                        let ih_ty = (pi [q: pos_type]
                            (arrow (id two, (call count_lt, (call strip_len, (var q)), (var k)), (two_one)),
                                (id bi, (call bitlist_to_bin, (call pad_to_bits, (var k), (var q))), (call bin.bin_pos_ctor, (var q)))));
                        (lam [ih: ih_ty, q: pos_type] {
                            let mp = (lam [q_: pos_type] {
                                let sn = (call count_s, (var k));
                                (arrow (id two, (call count_lt, (call strip_len, (var q_)), sn), (two_one)),
                                    (id bi, (call bitlist_to_bin, (call pad_to_bits, sn, (var q_))), (call bin.bin_pos_ctor, (var q_))))
                            });
                            let p1 = (lam [_h: (id two, (two_one), (two_one))]
                                (cong bi, bi, (lam [_z: bi] (call arith.bin_odd, (var _z))),
                                    (call bitlist_to_bin, (call bitlist_zeros, (var k))), (decl bin.bin_zero),
                                    (call bitlist_to_bin_zeros, (var k))));
                            let step = (expr |builder: &Builder<'_>, bit1: bool| kernel_term!(builder, {
        let pctor = (expr if bit1 { bin.pos_x1 } else { bin.pos_x0 });
        let bctor = (expr if bit1 { bit_1 } else { bit_0 });
        let bop = (expr if bit1 {
                                        arith.bin_odd
                                    } else {
                                        arith.bin_double
                                    });
        (lam [r: pos_type] {
            let sn = (call count_s, (var k));
            let ihp_type = (arrow (id two, (call count_lt, (call strip_len, (var r)), sn), (two_one)),
                (id bi, (call bitlist_to_bin, (call pad_to_bits, sn, (var r))), (call bin.bin_pos_ctor, (var r))));
            (lam [
                _ihp: ihp_type,
                h: (id two, (call count_lt, (call strip_len, (call pctor, (var r))), (call count_s, (var k))), (two_one)),
            ] {
                let remaining_count = (var k);
                let mst = (lam [st_: st] {
                    let k1 = (shift remaining_count, 0, 1);
                    let lhs_c = (apply strec0, (lam [_: st] ct), (lam [_t: bl, c: ct] (var c)),
                        (apply strec0, (lam [_: st] st),
                            (lam [t: bl, c: ct] (call strip_mk, (call bctor, (var t)), (call count_s, (var c)))),
                            (var st_)));
                    let rhs_c = (apply strec0, (lam [_: st] ct), (lam [_t: bl, c: ct] (var c)), (var st_));
                    (arrow (id two, (call count_lt, lhs_c, (call count_s, k1)), (two_one)),
                        (id two, (call count_lt, rhs_c, k1), (two_one)))
                });
                let h_r = (apply
                    (apply strec0, mst, (lam [_t: bl, c: ct, x: (id two, (call count_lt, (var c), (var k)), (two_one))] (var x)),
                        (call strip_msb, (var r))),
                    (var h));
                (cong bi, bi, (lam [_z: bi] (call bop, (var _z))),
                    (call bitlist_to_bin, (call pad_to_bits, remaining_count, (var r))),
                    (call bin.bin_pos_ctor, (var r)), (apply (var ih), (var r), h_r))
            })
        })
    }));
                            (apply prec, mp, p1, (expr step(builder, false)), (expr step(builder, true)), (var q))
                        })
                    });
                    (apply crec, motive, cz, cs, (var n))
                })
            }
        }?;

    // (j) `round_up_pos_zeros` :
    //     Π(n : Count) (q : BinPos). Id BinPos (round_up_pos q (bitlist_zeros n)) q
    //     Since `bitlist_rem_info (bitlist_zeros n) = MkRI Zero Zero` for ALL `n`!
    let rem_info_zeros = define_term! { arena, declarations,
        let ri = (decl rem_info_ty);
        let ct = (decl count);
        let crec = (decl_level count_rec, 0);
        let zz = (call ri_mk, (two_zero), (two_zero));
        (pi [n: (decl count)]
            (id ri, (call bitlist_rem_info, (call bitlist_zeros, (var n))), (call ri_mk, (two_zero), (two_zero))))
        := (lam [n: ct] {
            let cs = (lam [j: ct, ih: (id ri, (call bitlist_rem_info, (call bitlist_zeros, (var j))), zz)] {
                let mj = (lam [j_: ct]
                    (arrow (id ri, (call bitlist_rem_info, (call bitlist_zeros, (var j_))), zz),
                        (id ri, (call bitlist_rem_info, (call bit_0, (call bitlist_zeros, (var j_)))), zz)));
                let bs = (lam [k: ct] {
                    let function_type_2 = (arrow (id ri, (call bitlist_rem_info, (call bitlist_zeros, (var k))), zz),
                        (id ri, (call bitlist_rem_info, (call bit_0, (call bitlist_zeros, (var k)))), zz));
                    (lam [
                        _ih2: function_type_2,
                        h: (id ri, (call bitlist_rem_info, (call bitlist_zeros, (call count_s, (var k)))), zz),
                    ]
                        (var h))
                });
                (apply (apply crec, mj, (lam [_h: (id ri, zz, zz)] (refl ri, zz)), bs, (var j)), (var ih))
            });
            (apply crec, (lam [n_: ct] (id ri, (call bitlist_rem_info, (call bitlist_zeros, (var n_))), zz)), (refl ri, zz),
                cs, (var n))
        })
    }?;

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

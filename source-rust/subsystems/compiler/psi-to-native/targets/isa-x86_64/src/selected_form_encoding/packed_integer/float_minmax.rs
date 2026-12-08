use super::Insn;

/// Branchless XMM-only IEEE-754 `minNum` / `maxNum` with deterministic
/// signed-zero ordering (`-0.0 < +0.0`), matching AArch64 `fminnm` / `fmaxnm`
/// and Psi on all inputs (normal, `±0.0`, `±inf`, single NaN, and both NaN).
/// Inputs must be in `xmm0` (`a`) and `xmm1` (`b`); clobbers `xmm0..=xmm3`.
pub(super) fn float_minmax_num_insns(is_max: bool, is_f64: bool, dst: u8) -> Vec<Insn> {
    let mk_mm = |d, l, r| match (is_max, is_f64) {
        (false, false) => Insn::Vminps {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        },
        (true, false) => Insn::Vmaxps {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        },
        (false, true) => Insn::Vminpd {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        },
        (true, true) => Insn::Vmaxpd {
            destination_xmm: d,
            left_xmm: l,
            right_xmm: r,
        },
    };
    let mk_eq = |d, l, r| {
        if is_f64 {
            Insn::Vcmppd {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
                predicate: 0,
            }
        } else {
            Insn::Vcmpps {
                destination_xmm: d,
                left_xmm: l,
                right_xmm: r,
                predicate: 0,
            }
        }
    };
    if !is_max {
        vec![
            mk_mm(2, 0, 1),
            mk_mm(3, 1, 0),
            mk_eq(0, 2, 2),
            mk_eq(1, 3, 3),
            Insn::Vpand {
                destination_xmm: 3,
                left_xmm: 3,
                right_xmm: 1,
            },
            Insn::Vpor {
                destination_xmm: 1,
                left_xmm: 1,
                right_xmm: 0,
            },
            Insn::Vpandn {
                destination_xmm: 1,
                left_xmm: 1,
                right_xmm: 2,
            },
            Insn::Vpand {
                destination_xmm: 2,
                left_xmm: 2,
                right_xmm: 0,
            },
            Insn::Vpor {
                destination_xmm: 2,
                left_xmm: 2,
                right_xmm: 3,
            },
            Insn::Vpor {
                destination_xmm: dst,
                left_xmm: 2,
                right_xmm: 1,
            },
        ]
    } else {
        vec![
            mk_mm(2, 0, 1),
            mk_mm(3, 1, 0),
            mk_eq(0, 2, 2),
            mk_eq(1, 3, 3),
            Insn::Vpandn {
                destination_xmm: 0,
                left_xmm: 0,
                right_xmm: 3,
            },
            Insn::Vpand {
                destination_xmm: 3,
                left_xmm: 3,
                right_xmm: 2,
            },
            Insn::Vpor {
                destination_xmm: 3,
                left_xmm: 3,
                right_xmm: 0,
            },
            Insn::Vpand {
                destination_xmm: 3,
                left_xmm: 3,
                right_xmm: 1,
            },
            Insn::Vpandn {
                destination_xmm: 2,
                left_xmm: 1,
                right_xmm: 2,
            },
            Insn::Vpor {
                destination_xmm: dst,
                left_xmm: 3,
                right_xmm: 2,
            },
        ]
    }
}

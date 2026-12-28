// We verify that interprocedural constant-argument specialization clones a
// private internal helper called with compile-time constant arguments,
// preserves exact Psi == Native behavior across constant and dynamic call
// sites, and passes `--every-validator`.

use super::assert_inlining_and_every_validator;

const MAIN_SOURCE: &str = r#"
// A medium-sized private helper with a loop and constant-controlled mode/width
// branches so it is not trivially inlined into every call site, exercising
// interprocedural constant-argument specialization.
machine accumulate_block(base: u64, width: u64, mode: u64) -> u64 terminates? {
    transition width == 16u64 { true -> fast_16(base, mode), _ -> general_path(base, width, mode) }
    machine fast_16(base: u64, mode: u64) -> u64 terminates? {
        transition mode == 1u64 { true -> loop_fast(0u64, 16u64, base, 0u64), _ -> loop_alt(0u64, 16u64, base, 0u64) }
    }
    machine general_path(base: u64, width: u64, mode: u64) -> u64 terminates? {
        transition mode == 1u64 { true -> loop_fast(0u64, width, base, 100u64), _ -> loop_alt(0u64, width, base, 200u64) }
    }
    machine loop_fast(index: u64, limit: u64, base: u64, acc: u64) -> u64 terminates? {
        transition index < limit {
            true -> loop_fast(index +% 1u64, limit, base, acc +% ((base +% index) *% 3u64)),
            _ -> done(acc)
        }
    }
    machine loop_alt(index: u64, limit: u64, base: u64, acc: u64) -> u64 terminates? {
        transition index < limit {
            true -> loop_alt(index +% 1u64, limit, base, acc +% ((base +% index) *% 5u64)),
            _ -> done(acc)
        }
    }
    machine done(acc: u64) -> u64 { acc }
}

machine dynamic_width(step: u64) -> u64 {
    transition step == 0u64 { true -> w8(), _ -> w16() }
    machine w8() -> u64 { 8u64 }
    machine w16() -> u64 { 16u64 }
}

public machine start() terminates? crashes? Trap {
    let first_16: u64 = accumulate_block(10u64, 16u64, 1u64);
    let second_16: u64 = accumulate_block(20u64, 16u64, 1u64);
    let alt_16: u64 = accumulate_block(10u64, 16u64, 2u64);
    let dyn_w: u64 = dynamic_width(0u64);
    let dynamic_8: u64 = accumulate_block(5u64, dyn_w, 1u64);
    // 840 + 1320 + 1400 + 304 = 3864
    let total: u64 = first_16 +% second_16 +% alt_16 +% dynamic_8;
    transition total == 3864u64 { true -> ok(), _ -> fail() }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;

#[test]
fn constant_argument_specialization_preserves_psi_native_parity_and_passes_every_validator() {
    assert_inlining_and_every_validator(
        "omega-const-arg-specialization",
        "const_arg_specialization",
        MAIN_SOURCE,
    );
}

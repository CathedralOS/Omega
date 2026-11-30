//! Wrapping shifts reduce the entire count modulo the width of the value.
use super::program;

#[test]
fn high_bits_and_negative_counts_change_the_amount_of_a_thirteen_bit_shift() {
    program::assert_silent_return(
        r"
machine left(value: u13, count: u64) -> u13 crashes none {
    ((value as +Wrapping) << count) as -Wrapping
}
machine right(value: i13, count: u64) -> i13 crashes none {
    ((value as +Wrapping) >> count) as -Wrapping
}
machine signed(value: u13, count: i64) -> u13 crashes none {
    ((value as +Wrapping) << count) as -Wrapping
}
machine main() crashes Trap {
    match left(3u13, 9223372036854775819u64) == 192u13
        && right(-4096i13, 9223372036854775819u64) == -64i13
        && left(4096u13, 14u64) == 0u13
        && signed(1u13, -1i64) == 4096u13
        && signed(1u13, -9223372036854775808i64) == 32u13 {
        true -> {}, false -> { crash Trap; },
    }
}
",
    );
}

#[test]
fn unproved_exact_thirteen_bit_runtime_shift_is_refused() {
    let (output, detail) = program::invoke(
        r"
machine bad_left(value: u13, count: u64) -> u13 crashes none {
    value << count
}
machine main() crashes none {}
",
        &["--check"],
    );
    assert!(
        !output.status.success(),
        "expected unproved exact u13 shift to be refused:\n{detail}"
    );
}

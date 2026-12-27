// We verify that ranked slice walks across nested and top-level generic machines preserve const
// element arguments and reject non-shrinking or mismatched recursive calls.

use super::program;

const WALK: &str = include_str!("../../../fixtures/generics/run/ranked_nested_slice/main.omg");

#[test]
fn a_ranked_nested_slice_walk_returns_the_sum_at_each_constant() {
    program::assert_silent_return(WALK);
}

#[test]
fn forwarding_the_entire_generic_slice_fails_the_descent_check() {
    let source = WALK.replace("@items[1u64..]", "items");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("strict descent") && report.contains("walk"),
        "{report}"
    );
}

const TWO_TOPLEVEL: &str = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
{
    transition items.length > 0u64 {
        true -> step::<Capacity>(items, count), false -> count
    }
}
machine step<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
requires items.length > 0u64
{
    walk::<Capacity>(@items[1u64..], count +% items[0u64].code)
}
machine main() crashes? Trap {
    let a: Binding<3u64> = Binding { code: 7u64 };
    let b: Binding<3u64> = Binding { code: 11u64 };
    let items: [Binding<3u64>; 2] = [a, b];
    let c: Binding<5u64> = Binding { code: 21u64 };
    let others: [Binding<5u64>; 1] = [c];
    let first: u64 = walk::<3u64>(@items[..], 0u64);
    let second: u64 = walk::<5u64>(@others[..], 1u64);
    transition first == 18u64 && second == 22u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;

#[test]
fn two_toplevel_machines_preserve_const_element_argument_in_ranked_slice_walk() {
    program::assert_silent_return(TWO_TOPLEVEL);
}

#[test]
fn two_toplevel_machines_reject_nonshrinking_ranked_slice_walk() {
    let source = TWO_TOPLEVEL.replace("@items[1u64..]", "@items[..]");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("strict descent"), "{report}");
}

#[test]
fn two_toplevel_machines_reject_changed_const_element_argument() {
    let source = TWO_TOPLEVEL.replace(
        "walk::<Capacity>(@items[1u64..]",
        "walk::<5u64>(@items[1u64..]",
    );
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

const MUTABLE_NESTED: &str = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @mutable [Binding<Capacity>], delta: u64)
terminates by items -> Slice::Length
{
    transition items.length > 0u64 {
        true -> head(items, delta), false -> done()
    }
    machine head(items: @mutable [Binding<Capacity>], delta: u64)
    requires items.length > 0u64
    {
        items[0u64].code = items[0u64].code +% delta;
        transition { _ -> walk::<Capacity>(@mutable items[1u64..], delta) }
    }
    machine done() {}
}
machine main() crashes? Trap {
    let a: Binding<3u64> = Binding { code: 7u64 };
    let b: Binding<3u64> = Binding { code: 11u64 };
    mutable items: [Binding<3u64>; 2] = [a, b];
    walk::<3u64>(@mutable items[..], 2u64);
    transition items[0u64].code == 9u64 && items[1u64].code == 13u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;

#[test]
fn mutable_nested_slice_walk_preserves_const_element_argument() {
    program::assert_silent_return(MUTABLE_NESTED);
}

#[test]
fn mutable_nested_slice_walk_rejects_nonshrinking_recursion() {
    let source = MUTABLE_NESTED.replace("@mutable items[1u64..]", "@mutable items[..]");
    let (output, report) = program::invoke(&source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("strict descent"), "{report}");
}

const CONST_SIZED_HELPER_WALK: &str = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
data Boxed<const Capacity: u64> { items: [u64; Capacity]; }
machine apply<const Capacity: u64>(b: Binding<Capacity>, dst: @mutable Boxed<Capacity>)
requires Capacity >= 1u64
{
    dst.items[0u64] = dst.items[0u64] +% b.code;
}
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], dst: @mutable Boxed<Capacity>)
terminates by items -> Slice::Length
requires Capacity >= 1u64
{
    transition items.length > 0u64 {
        true -> head(items, dst), false -> done()
    }
    machine head(items: @[Binding<Capacity>], dst: @mutable Boxed<Capacity>)
    requires Capacity >= 1u64 && items.length > 0u64
    {
        let b: Binding<Capacity> = items[0u64];
        apply::<Capacity>(b, dst);
        transition { _ -> walk::<Capacity>(@items[1u64..], dst) }
    }
    machine done() {}
}
machine main() crashes? Trap {
    let a: Binding<3u64> = Binding { code: 7u64 };
    let b: Binding<3u64> = Binding { code: 11u64 };
    let items: [Binding<3u64>; 2] = [a, b];
    mutable dst: Boxed<3u64> = Boxed { items: [0u64, 0u64, 0u64] };
    walk::<3u64>(@items[..], @mutable dst);
    transition dst.items[0u64] == 18u64 {
        true -> {},
        false -> { crash Trap; },
    }
}
"#;

#[test]
fn nested_slice_walk_preserves_const_sized_borrowed_accumulator() {
    program::assert_silent_return(CONST_SIZED_HELPER_WALK);
}

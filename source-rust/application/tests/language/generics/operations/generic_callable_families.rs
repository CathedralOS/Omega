// We verify that polymorphic callable families (`machine<T>`) instantiate across distinct types in
// one body, keep inner binders separate from enclosing type parameters, and reject mismatched
// static signatures or effects.

use super::program;

const VISITOR_DECL: &str = "data Visitor = machine<T>(item: T) -> T reaches none;\n";

#[test]
fn generic_callable_families_run_across_multiple_types_and_distinguish_binders() {
    let source = r#"
data BoxA { value: u32; }
data BoxB { flag: bool8; }

data Visitor = machine<T>(item: T) -> T reaches none;
data MonoVisitor<T> = machine(item: T) -> T reaches none;
data ShadowVisitor<T> = machine<T>(item: T) -> T reaches none;

machine id<U>(item: U) -> U reaches none {
    item
}

machine only_u32(item: u32) -> u32 reaches none {
    item
}

machine visit_all<const V: Visitor>(a: u32, b: bool8, ba: BoxA, bb: BoxB) -> u32 reaches none {
    let x: u32 = V::<u32>(a);
    let y: bool8 = V::<bool8>(b);
    let ra: BoxA = V::<BoxA>(ba);
    let rb: BoxB = V::<BoxB>(bb);
    transition y {
        true -> check_rb(x, ra.value, rb.flag),
        false -> done(0u32),
    }
    machine check_rb(x: u32, v: u32, f: bool8) -> u32 reaches none {
        transition f {
            true -> check_x(x, v),
            false -> done(0u32),
        }
    }
    machine check_x(x: u32, v: u32) -> u32 reaches none {
        transition x == 7u32 {
            true -> done(v),
            false -> done(0u32),
        }
    }
    machine done(r: u32) -> u32 reaches none { r }
}

machine combine<T, const V: Visitor>(outer_val: T, count: u32) -> T reaches none {
    let checked_count: u32 = V::<u32>(count);
    let kept: T = V::<T>(outer_val);
    transition checked_count == count {
        true -> done(kept),
        false -> done(kept),
    }
    machine done(v: T) -> T reaches none { v }
}

machine use_mono<T, const M: MonoVisitor<T>>(x: T) -> T reaches none {
    M(x)
}

machine use_shadow<T, const S: ShadowVisitor<T>>(a: u32, b: bool8) -> u32 reaches none {
    let x: u32 = S::<u32>(a);
    let y: bool8 = S::<bool8>(b);
    transition y {
        true -> done(x),
        false -> done(0u32),
    }
    machine done(v: u32) -> u32 reaches none { v }
}

machine main() crashes? Trap {
    let first: u32 = visit_all::<id>(7u32, true, BoxA { value: 35u32 }, BoxB { flag: true });
    let keep_flag: bool8 = combine::<bool8, id>(true, first);
    let mono_val: u32 = use_mono::<u32, only_u32>(first);
    let shadowed: u32 = use_shadow::<bool8, id>(mono_val, keep_flag);
    transition shadowed == 35u32 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn generic_callable_families_reject_mismatched_binders_and_concrete_machines() {
    let use_both_visitor = r#"
machine use_both<const V: Visitor>(a: u32, b: bool8) -> u32 reaches none {
    let x: u32 = V::<u32>(a);
    let y: bool8 = V::<bool8>(b);
    transition y { true -> done(x), false -> done(0u32) }
    machine done(v: u32) -> u32 reaches none { v }
}
"#;
    let refusal_cases: &[(&str, &[&str])] = &[
        // 1. Concrete machine where `machine<T>` is required.
        (
            &format!(
                "{VISITOR_DECL}machine only_u32(item: u32) -> u32 reaches none {{ item }}\n{use_both_visitor}\nmachine main() {{ let r: u32 = use_both::<only_u32>(7u32, true); }}"
            ),
            &["its static parameters do not match"],
        ),
        // 2. Mismatched argument type in generic check form.
        (
            &format!(
                "{VISITOR_DECL}machine bad_call<const V: Visitor>(b: bool8) -> u32 reaches none {{ V::<u32>(b) }}\nmachine main() {{}}"
            ),
            &["scalar carrier `bool8`"],
        ),
        // 3. Returning `V::<u32>(count)` as enclosing `T`.
        (
            &format!(
                "{VISITOR_DECL}machine bad_combine<T, const V: Visitor>(outer_val: T, count: u32) -> T reaches none {{ V::<u32>(count) }}\nmachine main() {{}}"
            ),
            &[],
        ),
        // 4. Passing enclosing `outer_val: T` to `V::<u32>(outer_val)`.
        (
            &format!(
                "{VISITOR_DECL}machine bad_arg<T, const V: Visitor>(outer_val: T) -> u32 reaches none {{ V::<u32>(outer_val) }}\nmachine main() {{}}"
            ),
            &[],
        ),
        // 5. Enclosing `MonoVisitor<T>` does not introduce an invocation type binder.
        (
            r#"
data MonoVisitor<T> = machine(item: T) -> T reaches none;
machine only_u32(item: u32) -> u32 reaches none { item }
machine bad_mono<T, const M: MonoVisitor<T>>(x: T, b: bool8) -> bool8 reaches none { M::<bool8>(b) }
machine main() { let r: bool8 = bad_mono::<u32, only_u32>(1u32, true); }
"#,
            &["requires 0 static argument(s) and received 1"],
        ),
        // 6. Omitting explicit invocation type arguments on `Visitor = machine<T>`.
        (
            &format!(
                "{VISITOR_DECL}machine id<U>(item: U) -> U reaches none {{ item }}\nmachine missing_args<const V: Visitor>(a: u32) -> u32 reaches none {{ V(a) }}\nmachine main() {{ let r: u32 = missing_args::<id>(7u32); }}"
            ),
            &["requires 1 static argument(s) and received 0"],
        ),
        // 7. Inner binder `T` does not escape into the enclosing signature.
        (
            &format!(
                "{VISITOR_DECL}machine bad<const V: Visitor>(x: T) -> T reaches none {{ x }}\nmachine main() {{}}"
            ),
            &["unknown type name"],
        ),
        // 8. A trapping polymorphic callback must not satisfy a `crashes none` binder.
        (
            &format!(
                "{VISITOR_DECL}machine trapping_id<U>(item: U) -> U reaches none crashes? Trap {{ crash Trap; }}\n{use_both_visitor}\nmachine main() {{ let r: u32 = use_both::<trapping_id>(7u32, true); }}"
            ),
            &["cannot prove the crash guarantee of `trapping_id`"],
        ),
    ];
    for (source, expected_fragments) in refusal_cases {
        program::assert_check_refused(source, expected_fragments);
    }
}

#[test]
fn static_callbacks_keep_each_enclosing_record_application() {
    let source = r#"
data Wrapper<App> {
    app: App;
    delivered: bool8;
}

data Handler<State> = machine(state: @mutable State) -> bool8 reaches none;

machine deliver<State, const F: Handler<State>>(
    state: @mutable State
) -> bool8
    reaches none
{
    F(state)
}

machine receive<App>(
    wrapper: @mutable Wrapper<App>
) -> bool8
    reaches none
{
    wrapper.delivered = true;
    true
}

machine forward<App>(
    wrapper: @mutable Wrapper<App>
) -> bool8
    reaches none
{
    deliver::<Wrapper<App>, receive::<App>>(wrapper)
}

machine main() crashes? Trap {
    mutable wrapper: Wrapper<u64>;
    mutable tiny: Wrapper<u8>;
    let a: bool8 = forward::<u64>(@mutable wrapper);
    let b: bool8 = forward::<u8>(@mutable tiny);
    transition a && b && wrapper.delivered && tiny.delivered {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(source);
    let mismatch = source.replace("receive::<App>", "receive::<u32>");
    program::assert_check_refused(
        &mismatch,
        &["does not satisfy the callback binder", "deliver::F"],
    );
}

#[test]
fn callback_record_first_appears_inside_a_generic_machine() {
    let source = r#"
data Channel<Cursor, State> {
    cursor: Cursor;
    state: State;
    delivered: bool8;
}

data Sink<Context> = machine(context: @mutable Context) -> bool8;

machine dispatch<Context, const Send: Sink<Context>>(
    context: @mutable Context
) -> bool8 {
    Send(context)
}

machine write<Cursor, State>(
    channel: @mutable Channel<Cursor, State>
) -> bool8 {
    channel.delivered = true;
    true
}

machine forward<Cursor, State>(
    output: State,
    cursor: Cursor
) -> bool8 {
    mutable channel: Channel<Cursor, State> = Channel {
        cursor: cursor, state: output, delivered: false
    };
    let sent: bool8 = dispatch::<Channel<Cursor, State>, write::<Cursor, State>>(@mutable channel);
    sent && channel.delivered
}

machine main() crashes? Trap {
    let first: bool8 = forward::<u64, u8>(17, 2);
    let second: bool8 = forward::<u8, u64>(3, 19);
    transition first && second {
        true -> {},
        false -> { crash Trap; }
    }
}
"#;
    program::assert_silent_return(source);
    let mismatch = source.replace("write::<Cursor, State>", "write::<State, Cursor>");
    program::assert_check_refused(
        &mismatch,
        &["does not satisfy the callback binder", "dispatch::Send"],
    );
}

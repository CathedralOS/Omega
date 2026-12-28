// We verify that polymorphic callable families (`machine<T>`) instantiate across distinct types in
// one body, keep inner binders separate from enclosing type parameters, and reject mismatched
// static signatures or effects.

use super::program;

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
    // 1. Passing a concrete non-polymorphic machine where `machine<T>` is required.
    let concrete_for_poly = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine only_u32(item: u32) -> u32 reaches none { item }
machine use_both<const V: Visitor>(a: u32, b: bool8) -> u32 reaches none {
    let x: u32 = V::<u32>(a);
    let y: bool8 = V::<bool8>(b);
    transition y { true -> done(x), false -> done(0u32) }
    machine done(v: u32) -> u32 reaches none { v }
}
machine main() {
    let r: u32 = use_both::<only_u32>(7u32, true);
}
"#;
    let (output, report) = program::invoke(concrete_for_poly, &["--check"]);
    assert!(
        !output.status.success() && report.contains("its static parameters do not match"),
        "a concrete machine must not satisfy a generic callable binder:\n{report}"
    );

    // 2. Calling a generic callable parameter with a mismatched argument type
    //    must reject in its own generic check form (without any concrete caller).
    let wrong_argument_uncalled = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine bad_call<const V: Visitor>(b: bool8) -> u32 reaches none {
    V::<u32>(b)
}
machine main() {}
"#;
    let (output, report) = program::invoke(wrong_argument_uncalled, &["--check"]);
    assert!(
        !output.status.success() && report.contains("scalar carrier `bool8`"),
        "V::<u32>(bool8) must reject with a type mismatch:\n{report}"
    );

    // 3. Returning `V::<u32>(count)` as enclosing `T` must reject on an uncalled
    //    generic machine because inner `T` and enclosing `T` are distinct.
    let return_inner_as_outer = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine bad_combine<T, const V: Visitor>(outer_val: T, count: u32) -> T reaches none {
    V::<u32>(count)
}
machine main() {}
"#;
    let (output, report) = program::invoke(return_inner_as_outer, &["--check"]);
    assert!(
        !output.status.success(),
        "returning V::<u32>(count) as enclosing T must reject:\n{report}"
    );

    // 4. Passing enclosing `outer_val: T` to `V::<u32>(outer_val)` must reject.
    let pass_outer_to_concrete_inner = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine bad_arg<T, const V: Visitor>(outer_val: T) -> u32 reaches none {
    V::<u32>(outer_val)
}
machine main() {}
"#;
    let (output, report) = program::invoke(pass_outer_to_concrete_inner, &["--check"]);
    assert!(
        !output.status.success(),
        "passing enclosing T to V::<u32> must reject:\n{report}"
    );

    // 5. Enclosing `MonoVisitor<T>` does not introduce an invocation type binder.
    let monomorphic_given_type_argument = r#"
data MonoVisitor<T> = machine(item: T) -> T reaches none;
machine only_u32(item: u32) -> u32 reaches none { item }
machine bad_mono<T, const M: MonoVisitor<T>>(x: T, b: bool8) -> bool8 reaches none {
    M::<bool8>(b)
}
machine main() {
    let r: bool8 = bad_mono::<u32, only_u32>(1u32, true);
}
"#;
    let (output, report) = program::invoke(monomorphic_given_type_argument, &["--check"]);
    assert!(
        !output.status.success() && report.contains("requires 0 static argument(s) and received 1"),
        "supplying a type argument to enclosing MonoVisitor<T> must reject:\n{report}"
    );

    // 6. Omitting explicit invocation type arguments on `Visitor = machine<T>` rejects.
    let missing_type_argument = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine id<U>(item: U) -> U reaches none { item }
machine missing_args<const V: Visitor>(a: u32) -> u32 reaches none {
    V(a)
}
machine main() {
    let r: u32 = missing_args::<id>(7u32);
}
"#;
    let (output, report) = program::invoke(missing_type_argument, &["--check"]);
    assert!(
        !output.status.success() && report.contains("requires 1 static argument(s) and received 0"),
        "omitting required type arguments on a generic callable parameter must reject:\n{report}"
    );

    // 7. Inner binder `T` of `Visitor = machine<T>` does not escape into the enclosing signature.
    let escaping_inner_binder = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine bad<const V: Visitor>(x: T) -> T reaches none {
    x
}
machine main() {}
"#;
    let (output, report) = program::invoke(escaping_inner_binder, &["--check"]);
    assert!(
        !output.status.success() && report.contains("unknown type name"),
        "inner binder T must not escape into enclosing parameter or return types:\n{report}"
    );

    // 8. A trapping polymorphic callback must not satisfy a `crashes none` binder.
    let crash_violation = r#"
data Visitor = machine<T>(item: T) -> T reaches none;
machine trapping_id<U>(item: U) -> U reaches none crashes? Trap {
    crash Trap;
}
machine use_both<const V: Visitor>(a: u32, b: bool8) -> u32 reaches none {
    let x: u32 = V::<u32>(a);
    let y: bool8 = V::<bool8>(b);
    transition y { true -> done(x), false -> done(0u32) }
    machine done(v: u32) -> u32 reaches none { v }
}
machine main() {
    let r: u32 = use_both::<trapping_id>(7u32, true);
}
"#;
    let (output, report) = program::invoke(crash_violation, &["--check"]);
    assert!(
        !output.status.success()
            && report.contains("cannot prove the crash guarantee of `trapping_id`"),
        "a trapping polymorphic callback must not satisfy a crashes-none generic callable binder:\n{report}"
    );
}

//! Generic callable families (`Visitor = machine<T>(item: T) -> T`) instantiated
//! across distinct types in one body and kept distinct from enclosing binders
//! (`Visitor<T>` or `combine<T, const V: Visitor>`).

use super::program;

#[test]
fn generic_callable_families_run_across_multiple_types_and_distinguish_binders() {
    let source = r#"
data BoxA { value: u32; }
data BoxB { flag: bool; }

data Visitor = machine<T>(item: T) -> T reaches none crashes none;
data MonoVisitor<T> = machine(item: T) -> T reaches none crashes none;
data ShadowVisitor<T> = machine<T>(item: T) -> T reaches none crashes none;

machine id<U>(item: U) -> U reaches none crashes none {
    item
}

machine only_u32(item: u32) -> u32 reaches none crashes none {
    item
}

machine visit_all<const V: Visitor>(a: u32, b: bool, ba: BoxA, bb: BoxB) -> u32 reaches none crashes none {
    let x: u32 = V::<u32>(a);
    let y: bool = V::<bool>(b);
    let ra: BoxA = V::<BoxA>(ba);
    let rb: BoxB = V::<BoxB>(bb);
    transition y {
        true -> check_rb(x, ra.value, rb.flag),
        false -> done(0u32),
    }
    machine check_rb(x: u32, v: u32, f: bool) -> u32 reaches none crashes none {
        transition f {
            true -> check_x(x, v),
            false -> done(0u32),
        }
    }
    machine check_x(x: u32, v: u32) -> u32 reaches none crashes none {
        transition x == 7u32 {
            true -> done(v),
            false -> done(0u32),
        }
    }
    machine done(r: u32) -> u32 reaches none crashes none { r }
}

machine combine<T, const V: Visitor>(outer_val: T, count: u32) -> T reaches none crashes none {
    let checked_count: u32 = V::<u32>(count);
    let kept: T = V::<T>(outer_val);
    transition checked_count == count {
        true -> done(kept),
        false -> done(kept),
    }
    machine done(v: T) -> T reaches none crashes none { v }
}

machine use_mono<T, const M: MonoVisitor<T>>(x: T) -> T reaches none crashes none {
    M(x)
}

machine use_shadow<T, const S: ShadowVisitor<T>>(a: u32, b: bool) -> u32 reaches none crashes none {
    let x: u32 = S::<u32>(a);
    let y: bool = S::<bool>(b);
    transition y {
        true -> done(x),
        false -> done(0u32),
    }
    machine done(v: u32) -> u32 reaches none crashes none { v }
}

machine main() crashes Trap {
    let first: u32 = visit_all::<id>(7u32, true, BoxA { value: 35u32 }, BoxB { flag: true });
    let keep_flag: bool = combine::<bool, id>(true, first);
    let mono_val: u32 = use_mono::<u32, only_u32>(first);
    let shadowed: u32 = use_shadow::<bool, id>(mono_val, keep_flag);
    transition shadowed == 35u32 {
        true -> ok(),
        false -> fail(),
    }
    machine ok() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(source);
}

#[test]
fn generic_callable_families_reject_mismatched_binders_and_concrete_machines() {
    // 1. Passing a concrete non-polymorphic machine where `machine<T>` is required.
    let concrete_for_poly = r#"
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine only_u32(item: u32) -> u32 reaches none crashes none { item }
machine use_both<const V: Visitor>(a: u32, b: bool) -> u32 reaches none crashes none {
    let x: u32 = V::<u32>(a);
    let y: bool = V::<bool>(b);
    transition y { true -> done(x), false -> done(0u32) }
    machine done(v: u32) -> u32 reaches none crashes none { v }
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
    let wrong_arg_uncalled = r#"
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine bad_call<const V: Visitor>(b: bool) -> u32 reaches none crashes none {
    V::<u32>(b)
}
machine main() {}
"#;
    let (output, report) = program::invoke(wrong_arg_uncalled, &["--check"]);
    assert!(
        !output.status.success() && report.contains("scalar carrier `bool`"),
        "V::<u32>(bool) must reject with a type mismatch:\n{report}"
    );

    // 3. Returning `V::<u32>(count)` as enclosing `T` must reject on an uncalled
    //    generic machine because inner `T` and enclosing `T` are distinct.
    let return_inner_as_outer = r#"
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine bad_combine<T, const V: Visitor>(outer_val: T, count: u32) -> T reaches none crashes none {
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
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine bad_arg<T, const V: Visitor>(outer_val: T) -> u32 reaches none crashes none {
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
    let mono_given_type_arg = r#"
data MonoVisitor<T> = machine(item: T) -> T reaches none crashes none;
machine only_u32(item: u32) -> u32 reaches none crashes none { item }
machine bad_mono<T, const M: MonoVisitor<T>>(x: T, b: bool) -> bool reaches none crashes none {
    M::<bool>(b)
}
machine main() {
    let r: bool = bad_mono::<u32, only_u32>(1u32, true);
}
"#;
    let (output, report) = program::invoke(mono_given_type_arg, &["--check"]);
    assert!(
        !output.status.success() && report.contains("requires 0 static argument(s) and received 1"),
        "supplying a type argument to enclosing MonoVisitor<T> must reject:\n{report}"
    );

    // 6. Omitting explicit invocation type arguments on `Visitor = machine<T>` rejects.
    let missing_type_arg = r#"
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine id<U>(item: U) -> U reaches none crashes none { item }
machine missing_args<const V: Visitor>(a: u32) -> u32 reaches none crashes none {
    V(a)
}
machine main() {
    let r: u32 = missing_args::<id>(7u32);
}
"#;
    let (output, report) = program::invoke(missing_type_arg, &["--check"]);
    assert!(
        !output.status.success() && report.contains("requires 1 static argument(s) and received 0"),
        "omitting required type arguments on a generic callable parameter must reject:\n{report}"
    );

    // 7. Inner binder `T` of `Visitor = machine<T>` does not escape into the enclosing signature.
    let escaping_inner_binder = r#"
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine bad<const V: Visitor>(x: T) -> T reaches none crashes none {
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
data Visitor = machine<T>(item: T) -> T reaches none crashes none;
machine trapping_id<U>(item: U) -> U reaches none crashes Trap {
    crash Trap;
}
machine use_both<const V: Visitor>(a: u32, b: bool) -> u32 reaches none crashes none {
    let x: u32 = V::<u32>(a);
    let y: bool = V::<bool>(b);
    transition y { true -> done(x), false -> done(0u32) }
    machine done(v: u32) -> u32 reaches none crashes none { v }
}
machine main() {
    let r: u32 = use_both::<trapping_id>(7u32, true);
}
"#;
    let (output, report) = program::invoke(crash_violation, &["--check"]);
    assert!(
        !output.status.success() && report.contains("uncovered Trap crash route"),
        "a trapping polymorphic callback must not satisfy a crashes-none generic callable binder:\n{report}"
    );
}

// We verify through the CLI that generic `[copy]` and `[linear]` binders check the supplied type argument's multiplicity rather than accepting affine types whose body happens to check.

const COPY_BINDER: &str = "data Coin [copy] { value: u8; }
machine keep<T [copy]>(item: T) -> T { item }
machine main() crashes? Trap {
    let kept: Coin = keep::<Coin>(Coin { value: 3 });
    transition kept.value == 3 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";

const AFFINE_TO_LINEAR_BINDER: &str = "data Coin { value: u8; }
machine keep<T [linear]>(item: T) -> T { item }
machine main() crashes? Trap {
    let kept: Coin = keep::<Coin>(Coin { value: 3 });
    transition kept.value == 3 { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
";

const BUILD: &str = "use main.omg as app;
machine build(builder: @mutable BuildPlan) {
    builder.product = BuildProduct::Application { name: \"binder_properties\" };
    Build::bind(builder, linux_x86_64::ProgramEntry, |app|::main);
}
";

#[path = "../../../support/observations.rs"]
mod observations;

fn project(source: &str) -> platform_custody::temporary_directory::TemporaryDirectory {
    let root =
        platform_custody::temporary_directory::TemporaryDirectory::create("generic-binder", false)
            .unwrap();
    std::fs::write(root.path().join("main.omg"), source).unwrap();
    std::fs::write(root.path().join("build.omg"), BUILD).unwrap();
    root
}

#[test]
fn a_copy_binder_accepts_a_copy_type_and_refuses_an_affine_one() {
    observations::assert_silent_return(|| project(COPY_BINDER), &["main.omg"]);
    let affine = COPY_BINDER.replace("data Coin [copy]", "data Coin");
    let (result, output) = observations::run(&project(&affine), &["--check"], &["main.omg"]);
    assert!(
        !result.status.success(),
        "an affine type must not meet a `[copy]` binder"
    );
    assert!(
        output.contains(
            "type argument `Coin` for `T` has neither `[copy]` nor `[linear]` but the binder \
             requires `[copy]`"
        ),
        "{output}"
    );
}

// @Incomplete: we omit the `[linear]` positive twin here because the checker does not
// yet accept linear data with a cleanup machine in a signature.
#[test]
fn a_linear_binder_refuses_an_affine_type() {
    let (result, output) = observations::run(
        &project(AFFINE_TO_LINEAR_BINDER),
        &["--check"],
        &["main.omg"],
    );
    assert!(
        !result.status.success(),
        "an affine type must not meet a `[linear]` binder"
    );
    assert!(
        output.contains(
            "type argument `Coin` for `T` has neither `[copy]` nor `[linear]` but the binder \
             requires `[linear]`"
        ),
        "{output}"
    );
}

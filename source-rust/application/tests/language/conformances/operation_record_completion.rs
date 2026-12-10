//! Operation-record implementation completion: callable selection binding
//! expressions, structural callable widening without rebinding, ordinary
//! typed/erased trait fields, trait schema `requires` constraints (construction
//! and invariant-window mutation), open/closed contracts with transparent
//! refinements, and single-schema static/runtime materialization
//! (`wiki/spec/language/conformances.md#implementations-are-operation-records`,
//! `wiki/spec/language/conformances.md#binding-a-machine-to-a-requirement`).

use crate::program;

#[test]
fn callable_selection_binding_and_static_runtime_materialization_agree_on_psi_and_native() {
    let positive = r#"
trait Codec {
    machine encode(value: u32) -> u32 reaches none;
    machine decode(value: u32) -> u32 reaches none;
}

machine enc(value: u32) -> u32 reaches none { value +% 10u32 }
machine dec(value: u32) -> u32 reaches none { value -% 10u32 }

WireCodec satisfies Codec {
    Codec::encode = enc;
    Codec::decode = dec;
}

machine roundtrip_static<const Format: Codec>(value: u32) -> u32 reaches none {
    Format::decode(Format::encode(value))
}

machine roundtrip_dynamic(format: @Codec, value: u32) -> u32 reaches none {
    format.decode(format.encode(value))
}

machine main() crashes? Trap {
    let a: u32 = roundtrip_static::<WireCodec>(42u32);
    let dyn_codec: Codec = Codec {
        encode: (enc satisfies Codec::encode),
        decode: (dec satisfies Codec::decode),
    };
    let b: u32 = roundtrip_dynamic(@dyn_codec, 42u32);
    transition a == 42u32 && b == 42u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: bare unbound machine rejects in a requirement-bound field.
    let bare_unbound = r#"
trait Op { machine apply(x: u32) -> u32 reaches none; }
machine add_one(x: u32) -> u32 reaches none { x +% 1u32 }
machine main() {
    let _op: Op = Op { apply: add_one };
}
"#;
    let (output, report) = program::invoke(bare_unbound, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report
            .contains("a named callable type requires a selection bound to that exact requirement"),
        "{report}"
    );

    // Negative twin 2: rebinding an already-bound conformer rejects.
    let rebind_conformer = r#"
trait OpA { machine apply(x: u32) -> u32 reaches none; }
trait OpB { machine apply(x: u32) -> u32 reaches none; }
machine add_one(x: u32) -> u32 satisfies OpA::apply reaches none { x +% 1u32 }
machine main() {
    let _op: OpB = OpB { apply: (add_one satisfies OpB::apply) };
}
"#;
    let (output, report) = program::invoke(rebind_conformer, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("cannot bind declared conformer")
            && report.contains("already bound to its requirement and cannot be rebound"),
        "{report}"
    );

    // Negative twin 3: binding a parameter/value instead of a plain machine rejects.
    let bind_param = r#"
data Unary = machine(x: u32) -> u32 reaches none;
trait Op { machine apply(x: u32) -> u32 reaches none; }
machine bad(f: Unary) {
    let _op: Op = Op { apply: (f satisfies Op::apply) };
}
machine main() {}
"#;
    let (output, report) = program::invoke(bind_param, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("only a plain machine can be bound"),
        "{report}"
    );
}

#[test]
fn projected_requirement_callable_widens_into_structural_field_without_rebinding() {
    let positive = r#"
data Unary = machine(x: u32) -> u32 reaches none;

trait Op {
    machine apply(x: u32) -> u32 reaches none;
}

data Wrapper {
    f: Unary;
}

trait Consumer {
    machine run(x: u32) -> u32 reaches none;
    helper: Unary;
}

machine add_one(x: u32) -> u32 satisfies Op::apply reaches none { x +% 1u32 }
machine double(x: u32) -> u32 satisfies Consumer::run reaches none { x +% x }

machine main() crashes? Trap {
    let op: Op = Op { apply: add_one };
    let w: Wrapper = Wrapper { f: op.apply };
    let c: Consumer = Consumer { run: double, helper: op.apply };
    let a: u32 = w.f(5u32);
    let b: u32 = c.run(c.helper(5u32));
    transition a == 6u32 && b == 12u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin: forwarding a requirement-bound selection into another
    // trait's `machine` requirement field must reject (no rebinding).
    let no_rebinding = r#"
trait OpA { machine apply(x: u32) -> u32 reaches none; }
trait OpB { machine apply(x: u32) -> u32 reaches none; }
machine add_one(x: u32) -> u32 satisfies OpA::apply reaches none { x +% 1u32 }
machine main() {
    let a: OpA = OpA { apply: add_one };
    let _b: OpB = OpB { apply: a.apply };
}
"#;
    let (output, report) = program::invoke(no_rebinding, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn trait_schema_typed_erased_fields_and_requires_constraints_check_init_and_mutation() {
    let positive = r#"
trait PositiveBias requires bias > 0u32 {
    machine apply(x: u32) -> u32 reaches none;
    bias: u32;
    tag [erased]: u32;
}

machine add_one(x: u32) -> u32 satisfies PositiveBias::apply reaches none { x +% 1u32 }

machine main() crashes? Trap {
    mutable op: PositiveBias = PositiveBias {
        apply: add_one,
        bias: 3u32,
        tag: 9u32,
    };
    let first: u32 = op.apply(op.bias);
    op.bias = 5u32;
    let second: u32 = op.apply(op.bias);
    transition first == 4u32 && second == 6u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: violating schema `requires` at construction rejects.
    let bad_init = r#"
trait PositiveBias requires bias > 0u32 {
    machine apply(x: u32) -> u32 reaches none;
    bias: u32;
}
machine add_one(x: u32) -> u32 satisfies PositiveBias::apply reaches none { x +% 1u32 }
machine main() {
    let _op: PositiveBias = PositiveBias { apply: add_one, bias: 0u32 };
}
"#;
    let (output, report) = program::invoke(bad_init, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("cannot prove requires clause"), "{report}");

    // Negative twin 2: violating schema `requires` on mutation without repair rejects.
    let bad_mutation = r#"
trait PositiveBias requires bias > 0u32 {
    machine apply(x: u32) -> u32 reaches none;
    bias: u32;
}
machine add_one(x: u32) -> u32 satisfies PositiveBias::apply reaches none { x +% 1u32 }
machine main() {
    mutable op: PositiveBias = PositiveBias { apply: add_one, bias: 1u32 };
    op.bias = 0u32;
}
"#;
    let (output, report) = program::invoke(bad_mutation, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("invariant window"), "{report}");
}

#[test]
fn open_contracts_reject_runtime_materialization_and_accept_after_refinement_closing() {
    let positive = r#"
trait OpenOp {
    machine apply(x: u32) -> u32;
}

trait ClosedOp = OpenOp {
    machine * reaches none;
}

Impl satisfies OpenOp {
    machine apply(x: u32) -> u32 reaches none { x +% 1u32 }
}

machine main() crashes? Trap {
    let op: ClosedOp = ClosedOp { apply: Impl::apply };
    let r: u32 = op.apply(41u32);
    transition r == 42u32 {
        true -> done(),
        false -> wrong(),
    }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#;
    program::assert_silent_return(positive);

    // Negative twin 1: unrefined open reach contract rejects runtime materialization.
    let open_reach = r#"
trait OpenOp {
    machine apply(x: u32) -> u32;
}
Impl satisfies OpenOp {
    machine apply(x: u32) -> u32 reaches none { x +% 1u32 }
}
machine main() {
    let _op: OpenOp = OpenOp { apply: Impl::apply };
}
"#;
    let (output, report) = program::invoke(open_reach, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("runtime callable has an open service ceiling"),
        "{report}"
    );

    // Negative twin 2: open generic member rejects runtime materialization.
    let open_generic = r#"
trait GenOp {
    machine id<T>(x: T) -> T reaches none;
}
Impl satisfies GenOp {
    machine id<T>(x: T) -> T reaches none { x }
}
machine main() {
    let _op: GenOp = GenOp { id: Impl::id };
}
"#;
    let (output, report) = program::invoke(open_generic, &["--check"]);
    assert!(!output.status.success(), "{report}");

    // Negative twin 3: machine exceeding the closed refinement's ceiling rejects.
    let exceeds_refinement = r#"
boundary trait Net {
    machine ping() -> u32 reaches Net;
}
trait OpenOp {
    machine apply(x: u32) -> u32;
}
trait ClosedOp = OpenOp {
    machine * reaches none;
}
NetImpl satisfies OpenOp {
    machine apply(x: u32) -> u32 reaches Net { x +% Net::ping() }
}
machine main() reaches Net {
    let _op: ClosedOp = ClosedOp { apply: NetImpl::apply };
}
"#;
    let (output, report) = program::invoke(exceeds_refinement, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(
        report.contains("selected machine exceeds the callable service ceiling"),
        "{report}"
    );

    // Negative twin 4: conflicting inherited defaults reject without explicit choice.
    let conflicting_defaults = r#"
trait A { machine op() -> u32 reaches none { 1u32 } }
trait B { machine op() -> u32 reaches none { 2u32 } }
trait Both: A + B {}
Impl satisfies Both {}
machine main() {
    let _r: u32 = Impl::op();
}
"#;
    let (output, report) = program::invoke(conflicting_defaults, &["--check"]);
    assert!(!output.status.success(), "{report}");
}

#[test]
fn transparent_refinement_removes_only_the_authored_operational_possibilities() {
    fn check(clause: &str, slow: &str, fast: &str, accepted: bool) {
        let source = format!(
            "trait Base {{ machine slow() blocks? suspends?; machine fast() blocks? suspends?; }}
             trait Refined = Base {{ machine {clause}; }}
             trait Needs<const Impl: Refined> {{}}
             Choice satisfies Base {{ machine slow() {slow} {{}} machine fast() {fast} {{}} }}
             Chosen satisfies Needs<Choice> {{}}
             machine main() {{}}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(output.status.success(), accepted, "{source}\n{report}");
    }
    check("* suspends false blocks false", "", "", true);
    check("slow blocks false", "suspends?", "blocks?", true);
    check("slow reaches none", "suspends? blocks?", "", true);
    check("* blocks false", "", "blocks?", false);
    check("slow suspends false", "suspends?", "", false);

    let forward = "trait Base { machine slow() blocks?; } trait Refined = Base { machine * blocks false; } trait Needs<const Impl: Refined> {} Chosen satisfies Needs<Choice> {} machine may_block() blocks? {} Choice satisfies Base { slow = may_block; } machine main() {}";
    let (output, report) = program::invoke(forward, &["--check"]);
    assert!(!output.status.success(), "{report}");
    assert!(report.contains("outside the callable contract"), "{report}");

    for ordinary in [
        "trait Base { machine slow() blocks false; }",
        "machine slow() suspends false {}",
        "trait Base { machine slow() blocks?; } trait Refined = Base { machine slow blocks true; }",
    ] {
        let (output, report) =
            program::invoke(&format!("{ordinary} machine main() {{}}"), &["--check"]);
        assert!(!output.status.success(), "{ordinary}\n{report}");
        assert!(report.contains("found keyword"), "{report}");
    }
}

#[test]
fn materialized_refinement_preserves_a_base_effect_until_explicitly_removed() {
    for (clause, effect, accepted) in [
        ("reaches none", "blocks?", true),
        ("blocks false", "", true),
        ("blocks false", "blocks?", false),
    ] {
        let source = format!(
            "trait Base {{ machine slow() reaches none blocks?; }}
             trait Refined = Base {{ machine slow {clause}; }}
             Choice satisfies Base {{ machine slow() reaches none {effect} {{}} }}
             machine main() {{ let value: Refined = Refined {{ slow: Choice::slow }}; }}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(output.status.success(), accepted, "{source}\n{report}");
        if !accepted {
            assert!(report.contains("outside the callable contract"), "{report}");
        }
    }
}

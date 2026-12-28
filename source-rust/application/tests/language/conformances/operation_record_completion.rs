// We test operation-record completion: callable selection bindings, structural
// widening without rebinding, schema `requires` invariants, open-contract refusal,
// and transparent operational refinements.

use crate::program;

fn assert_check_refused(source: &str, expected_fragments: &[&str]) {
    let (output, report) = program::invoke(source, &["--check"]);
    assert!(!output.status.success(), "{report}");
    for fragment in expected_fragments {
        assert!(report.contains(fragment), "{report}");
    }
}

#[test]
fn callable_selection_binding_and_static_runtime_materialization_agree_on_psi_and_native() {
    program::assert_silent_return(
        r#"
trait Codec {
    machine encode(value: u32) -> u32 reaches none;
    machine decode(value: u32) -> u32 reaches none;
}
machine enc(value: u32) -> u32 reaches none { value +% 10u32 }
machine dec(value: u32) -> u32 reaches none { value -% 10u32 }
WireCodec satisfies Codec { Codec::encode = enc; Codec::decode = dec; }
machine roundtrip_static<const Format: Codec>(value: u32) -> u32 reaches none { Format::decode(Format::encode(value)) }
machine roundtrip_dynamic(format: @Codec, value: u32) -> u32 reaches none { invoke format.decode(invoke format.encode(value)) }
machine main() crashes? Trap {
    let a: u32 = roundtrip_static::<WireCodec>(42u32);
    let dyn_codec: Codec = Codec {
        encode: (enc satisfies Codec::encode),
        decode: (dec satisfies Codec::decode),
    };
    let b: u32 = roundtrip_dynamic(@dyn_codec, 42u32);
    transition a == 42u32 && b == 42u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    );

    let negative_cases: [(&str, &[&str]); 3] = [
        // Negative twin 1: bare unbound machine rejects in a requirement-bound field.
        (
            "trait Op { machine apply(x: u32) -> u32 reaches none; }\n\
             machine add_one(x: u32) -> u32 reaches none { x +% 1u32 }\n\
             machine main() { let _op: Op = Op { apply: add_one }; }\n",
            &["a named callable type requires a selection bound to that exact requirement"],
        ),
        // Negative twin 2: rebinding an already-bound conformer rejects.
        (
            "trait OpA { machine apply(x: u32) -> u32 reaches none; }\n\
             trait OpB { machine apply(x: u32) -> u32 reaches none; }\n\
             machine add_one(x: u32) -> u32 satisfies OpA::apply reaches none { x +% 1u32 }\n\
             machine main() { let _op: OpB = OpB { apply: (add_one satisfies OpB::apply) }; }\n",
            &[
                "cannot bind declared conformer",
                "already bound to its requirement and cannot be rebound",
            ],
        ),
        // Negative twin 3: binding a parameter/value instead of a plain machine rejects.
        (
            "data Unary = machine(x: u32) -> u32 reaches none;\n\
             trait Op { machine apply(x: u32) -> u32 reaches none; }\n\
             machine bad(f: Unary) { let _op: Op = Op { apply: (f satisfies Op::apply) }; }\n\
             machine main() {}\n",
            &["only a plain machine can be bound"],
        ),
    ];
    for (source, expected_fragments) in negative_cases {
        assert_check_refused(source, expected_fragments);
    }
}

#[test]
fn projected_requirement_callable_widens_into_structural_field_without_rebinding() {
    program::assert_silent_return(
        r#"
data Unary = machine(x: u32) -> u32 reaches none;
trait Op { machine apply(x: u32) -> u32 reaches none; }
data Wrapper { f: Unary; }
trait Consumer { machine run(x: u32) -> u32 reaches none; helper: Unary; }
machine add_one(x: u32) -> u32 satisfies Op::apply reaches none { x +% 1u32 }
machine double(x: u32) -> u32 satisfies Consumer::run reaches none { x +% x }
machine main() crashes? Trap {
    let op: Op = Op { apply: add_one };
    let wrapper: Wrapper = Wrapper { f: op.apply };
    let consumer: Consumer = Consumer { run: double, helper: op.apply };
    let a: u32 = invoke wrapper.f(5u32);
    let b: u32 = invoke consumer.run(invoke consumer.helper(5u32));
    transition a == 6u32 && b == 12u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    );

    // Negative twin: forwarding a requirement-bound selection into another
    // trait's `machine` requirement field must reject (no rebinding).
    assert_check_refused(
        "trait OpA { machine apply(x: u32) -> u32 reaches none; }\n\
         trait OpB { machine apply(x: u32) -> u32 reaches none; }\n\
         machine add_one(x: u32) -> u32 satisfies OpA::apply reaches none { x +% 1u32 }\n\
         machine main() { let a: OpA = OpA { apply: add_one }; let _b: OpB = OpB { apply: a.apply }; }\n",
        &[],
    );
}

#[test]
fn trait_schema_typed_erased_fields_and_requires_constraints_check_init_and_mutation() {
    program::assert_silent_return(
        r#"
trait PositiveBias requires bias > 0u32 {
    machine apply(x: u32) -> u32 reaches none;
    bias: u32;
    tag [erased]: u32;
}
machine add_one(x: u32) -> u32 satisfies PositiveBias::apply reaches none { x +% 1u32 }
machine main() crashes? Trap {
    mutable op: PositiveBias = PositiveBias { apply: add_one, bias: 3u32, tag: 9u32 };
    let first: u32 = invoke op.apply(op.bias);
    op.bias = 5u32;
    let second: u32 = invoke op.apply(op.bias);
    transition first == 4u32 && second == 6u32 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes? Trap { crash Trap; }
}
"#,
    );

    let positive_bias_prelude = "trait PositiveBias requires bias > 0u32 { machine apply(x: u32) -> u32 reaches none; bias: u32; }\n\
                                 machine add_one(x: u32) -> u32 satisfies PositiveBias::apply reaches none { x +% 1u32 }\n";
    for (main_body, expected_fragment) in [
        // Negative twin 1: violating schema `requires` at construction rejects.
        (
            "let _op: PositiveBias = PositiveBias { apply: add_one, bias: 0u32 };",
            "cannot prove requires clause",
        ),
        // Negative twin 2: violating schema `requires` on mutation without repair rejects.
        (
            "mutable op: PositiveBias = PositiveBias { apply: add_one, bias: 1u32 }; op.bias = 0u32;",
            "invariant window",
        ),
    ] {
        assert_check_refused(
            &format!("{positive_bias_prelude}machine main() {{ {main_body} }}\n"),
            &[expected_fragment],
        );
    }
}

#[test]
fn open_contracts_reject_runtime_materialization_and_accept_after_refinement_closing() {
    let open_op_prelude = "trait OpenOp { machine apply(x: u32) -> u32; }\n";
    let closed_op_decl = "trait ClosedOp = OpenOp { machine * reaches none; }\n";
    program::assert_silent_return(&format!(
        "{open_op_prelude}{closed_op_decl}\
         Impl satisfies OpenOp {{ machine apply(x: u32) -> u32 reaches none {{ x +% 1u32 }} }}\n\
         machine main() crashes? Trap {{\n\
             let op: ClosedOp = ClosedOp {{ apply: Impl::apply }};\n\
             let r: u32 = invoke op.apply(41u32);\n\
             transition r == 42u32 {{ true -> done(), false -> wrong() }}\n\
             machine done() {{}}\n\
             machine wrong() crashes? Trap {{ crash Trap; }}\n\
         }}\n"
    ));

    let negative_cases: [(String, &[&str]); 4] = [
        // Negative twin 1: unrefined open reach contract rejects runtime materialization.
        (
            format!(
                "{open_op_prelude}\
                 Impl satisfies OpenOp {{ machine apply(x: u32) -> u32 reaches none {{ x +% 1u32 }} }}\n\
                 machine main() {{ let _op: OpenOp = OpenOp {{ apply: Impl::apply }}; }}\n"
            ),
            &["runtime callable has an open service ceiling"],
        ),
        // Negative twin 2: open generic member rejects runtime materialization.
        (
            "trait GenOp { machine id<T>(x: T) -> T reaches none; }\n\
             Impl satisfies GenOp { machine id<T>(x: T) -> T reaches none { x } }\n\
             machine main() { let _op: GenOp = GenOp { id: Impl::id }; }\n"
                .to_owned(),
            &[],
        ),
        // Negative twin 3: machine exceeding the closed refinement's ceiling rejects.
        (
            format!(
                "boundary trait Net {{ machine ping() -> u32 reaches Net; }}\n\
                 {open_op_prelude}{closed_op_decl}\
                 NetImpl satisfies OpenOp {{ machine apply(x: u32) -> u32 reaches Net {{ x +% Net::ping() }} }}\n\
                 machine main() reaches Net {{ let _op: ClosedOp = ClosedOp {{ apply: NetImpl::apply }}; }}\n"
            ),
            &["selected machine exceeds the callable service ceiling"],
        ),
        // Negative twin 4: conflicting inherited defaults reject without explicit choice.
        (
            "trait A { machine op() -> u32 reaches none { 1u32 } }\n\
             trait B { machine op() -> u32 reaches none { 2u32 } }\n\
             trait Both: A + B {}\n\
             Impl satisfies Both {}\n\
             machine main() { let _r: u32 = Impl::op(); }\n"
                .to_owned(),
            &[],
        ),
    ];
    for (source, expected_fragments) in negative_cases {
        assert_check_refused(&source, expected_fragments);
    }
}

#[test]
fn transparent_refinement_removes_only_the_authored_operational_possibilities() {
    for (clause, slow_effects, fast_effects, expected_accepted) in [
        ("* suspends false blocks false", "", "", true),
        ("slow blocks false", "suspends?", "blocks?", true),
        ("slow reaches none", "suspends? blocks?", "", true),
        ("* blocks false", "", "blocks?", false),
        ("slow suspends false", "suspends?", "", false),
    ] {
        let source = format!(
            "trait Base {{ machine slow() blocks? suspends?; machine fast() blocks? suspends?; }}\n\
             trait Refined = Base {{ machine {clause}; }}\n\
             trait Needs<const Impl: Refined> {{}}\n\
             Choice satisfies Base {{ machine slow() {slow_effects} {{}} machine fast() {fast_effects} {{}} }}\n\
             Chosen satisfies Needs<Choice> {{}}\n\
             machine main() {{}}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(
            output.status.success(),
            expected_accepted,
            "{source}\n{report}"
        );
    }

    assert_check_refused(
        "trait Base { machine slow() blocks?; } trait Refined = Base { machine * blocks false; } \
         trait Needs<const Impl: Refined> {} Chosen satisfies Needs<Choice> {} \
         machine may_block() blocks? {} Choice satisfies Base { Base::slow = may_block; } machine main() {}",
        &["blocks ceiling is false"],
    );

    for invalid_declaration in [
        "trait Base { machine slow() blocks false; }",
        "machine slow() suspends false {}",
        "trait Base { machine slow() blocks?; } trait Refined = Base { machine slow blocks true; }",
    ] {
        assert_check_refused(
            &format!("{invalid_declaration} machine main() {{}}"),
            &["found keyword"],
        );
    }
}

#[test]
fn materialized_refinement_preserves_a_base_effect_until_explicitly_removed() {
    for (clause, effect, expected_accepted) in [
        ("reaches none", "blocks?", true),
        ("blocks false", "", true),
        ("blocks false", "blocks?", false),
    ] {
        let source = format!(
            "trait Base {{ machine slow() reaches none blocks?; }}\n\
             trait Refined = Base {{ machine slow {clause}; }}\n\
             machine selected() reaches none {effect} {{}}\n\
             machine main() {{ let value: Refined = Refined {{ slow: (selected satisfies Base::slow) }}; }}"
        );
        let (output, report) = program::invoke(&source, &["--check"]);
        assert_eq!(
            output.status.success(),
            expected_accepted,
            "{source}\n{report}"
        );
        if !expected_accepted {
            assert!(report.contains("outside the callable contract"), "{report}");
        }
    }
}

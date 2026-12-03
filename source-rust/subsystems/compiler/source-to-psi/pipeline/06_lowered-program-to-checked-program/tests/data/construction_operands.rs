//! Stage 05 must hand each written operand of a record or case construction
//! to the field it was written for, and the zero for an omitted field (`..`)
//! to that field's own slot with that field's own type. The lowered-form
//! checker then judges the data's `requires` clause on the operand in the
//! slot the clause reads. These tests lower constructions whose twins write
//! or omit another field, and change one field's operand in the lowered
//! program to require the checker's verdict to follow.
//!
//! Immediately consumed literals owe their default domain at construction.
//! Mutable literals owe the same domain when the initialized place is next
//! observed or released. Written operands keep their authored evaluation
//! order in both forms (`wiki/spec/language/data_and_literals.md`, "Explicit
//! field omission"; `wiki/spec/language/expressions.md`, "Evaluation schedule").

#[path = "../support/source_handoff.rs"]
mod program;

use program::{Program, operation_mut, the_operation};
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType, ValueId};
use terminal_psi::{
    OperationKind, RecordFieldInitializer, RecordFieldValue, StructuralTypeShape, TerminalMachine,
};

/// The constant an operation of `machine` produced as `value`, written as
/// `<value>:<type>`, or the source text of the operation that produced it.
fn producer(program: &Program, machine: &TerminalMachine, value: ValueId) -> String {
    let operation = machine
        .operations()
        .find(|operation| {
            operation
                .result
                .scalar()
                .is_some_and(|result| result.id == value)
        })
        .unwrap_or_else(|| panic!("nothing produces {value:?}"));
    match &operation.kind {
        OperationKind::IntegerConstant { value: constant } => {
            let scalar = operation.result.scalar().unwrap();
            let constant = match constant {
                IntegerValue::Unsigned(value) => value.to_string(),
                IntegerValue::Signed(value) => value.to_string(),
            };
            let ScalarType::Integer(integer) = scalar.scalar_type else {
                panic!("integer constant requires an integer result");
            };
            let bits = integer.bits().expect("a fixed-width field");
            assert_eq!(
                integer,
                IntegerType::new(IntegerSign::Unsigned, bits).unwrap()
            );
            format!("{constant}:u{bits}")
        }
        OperationKind::BooleanConstant { value } => value.to_string(),
        _ => program.written(machine, operation.id),
    }
}

/// The name of each field the construction initializes, in the order it
/// lists them, with what produced its operand.
fn initialized(
    program: &Program,
    machine: &TerminalMachine,
    fields: &[RecordFieldInitializer],
    names: &[(semantic_vocabulary::StructuralFieldId, String)],
) -> Vec<(String, String)> {
    fields
        .iter()
        .map(|initializer| {
            let name = names
                .iter()
                .find(|(id, _)| *id == initializer.field)
                .map(|(_, name)| name.clone())
                .unwrap_or_else(|| panic!("unknown field {:?}", initializer.field));
            let RecordFieldValue::Scalar { value, .. } = initializer.value else {
                panic!("a scalar field: {initializer:?}")
            };
            (name, producer(program, machine, value))
        })
        .collect()
}

/// Every field stage 05 declared, by its identity and name.
fn field_names(program: &Program) -> Vec<(semantic_vocabulary::StructuralFieldId, String)> {
    let module = &program.elaboration().module;
    module
        .types
        .structural_types
        .iter()
        .flat_map(|declared| match &declared.shape {
            StructuralTypeShape::Record { fields, .. } => fields.clone(),
            StructuralTypeShape::Sum { .. } => declared
                .shape
                .cases()
                .iter()
                .flat_map(|case| case.fields.clone())
                .collect(),
            _ => Vec::new(),
        })
        .map(|field| {
            (
                field.id,
                module.identities.text(field.identity).unwrap().to_owned(),
            )
        })
        .collect()
}

fn record_fields(
    machine: &TerminalMachine,
) -> (semantic_vocabulary::OperationId, &[RecordFieldInitializer]) {
    let operation = the_operation(machine, |kind| {
        matches!(kind, OperationKind::EstablishRecord { .. })
    });
    let OperationKind::EstablishRecord { fields } = &operation.kind else {
        unreachable!()
    };
    (operation.id, fields)
}

/// `Options { count: 1, .. }` gives `count` the written 1 and `retries`,
/// a `u16`, its own zero. Writing `retries` instead moves the written value
/// to `retries` and the `u8` zero to `count`.
#[test]
fn an_omitted_field_gets_the_zero_of_its_own_slot_and_type() {
    let options = "data Options { count: u8; retries: u16; }";
    for (written, expected) in [
        (
            "count: 1",
            [
                ("count", String::from("1:u8")),
                ("retries", String::from("0:u16")),
            ],
        ),
        (
            "retries: 1",
            [
                ("count", String::from("0:u8")),
                ("retries", String::from("1:u16")),
            ],
        ),
    ] {
        let program = Program::of(&format!(
            "{options} machine build() -> Options {{ Options {{ {written}, .. }} }}"
        ));
        let build = program.machine("build");
        let names = field_names(&program);
        let (_, fields) = record_fields(build);
        let expected: Vec<_> = expected
            .iter()
            .map(|(name, value)| (name.to_string(), value.clone()))
            .collect();
        assert_eq!(
            initialized(&program, build, fields, &names),
            expected,
            "{written}"
        );
        program.judged(|_| {}).accepted();
    }
}

/// `Choice::First { y: right(), x: left(), .. }` calls `right` before
/// `left` because that is the order they are written, then hands `x` the
/// result of `left`, `flag` its Boolean zero and `y` the result of `right`,
/// in declaration order, on the constructed case.
#[test]
fn a_case_construction_runs_its_operands_in_written_order_and_fills_declared_fields() {
    let program = Program::of(
        "data Choice { case First(x: u8, flag: bool, y: u8); case Other(flag: bool); } \
         machine left() -> u8 { 1u8 } machine right() -> u8 { 2u8 } \
         machine build() -> Choice { Choice::First { y: right(), x: left(), .. } }",
    );
    let build = program.machine("build");
    let calls: Vec<_> = build
        .operations()
        .filter(|operation| matches!(operation.kind, OperationKind::Call { .. }))
        .map(|operation| program.written(build, operation.id))
        .collect();
    assert_eq!(calls, ["right()", "left()"]);
    let operation = the_operation(build, |kind| {
        matches!(kind, OperationKind::EstablishStructuralCase { .. })
    });
    let OperationKind::EstablishStructuralCase {
        result_case,
        fields,
    } = &operation.kind
    else {
        unreachable!()
    };
    let names = field_names(&program);
    assert_eq!(
        initialized(&program, build, fields, &names),
        [
            ("x".to_owned(), "left()".to_owned()),
            ("flag".to_owned(), "false".to_owned()),
            ("y".to_owned(), "right()".to_owned()),
        ]
    );
    let module = &program.elaboration().module;
    let first = module
        .types
        .structural_types
        .iter()
        .flat_map(|declared| declared.shape.cases())
        .find(|case| case.id == *result_case)
        .expect("the constructed case is declared");
    assert_eq!(module.identities.text(first.identity), Some("First"));
    program.judged(|_| {}).accepted();
}

/// `Options requires self.n > 0` is judged on the operand in the `n` slot.
/// The zero `..` supplies for `n` does not satisfy it, and neither does a
/// written 0; a written 1 does. Moving the 0 written for `count` into the
/// `n` slot of the lowered construction makes the checker reject it.
#[test]
fn a_data_requirement_is_judged_on_the_operand_in_the_slot_it_reads() {
    let options = "data Options requires self.n > 0 { count: u8; n: u8; }";
    let build = |literal: &str| {
        Program::of(&format!(
            "{options} machine build() -> Options {{ {literal} }}"
        ))
    };
    let owed = |program: &Program| {
        let rejection = program.judged(|_| {}).rejected();
        assert!(
            rejection
                .unproved
                .iter()
                .all(|kind| kind.starts_with("DataDomain")),
            "{rejection:?}"
        );
        rejection.unproved.len()
    };
    assert_eq!(owed(&build("Options { count: 1, .. }")), 1);
    assert_eq!(owed(&build("Options { count: 1, n: 0 }")), 1);
    let lawful = build("Options { count: 0, n: 1 }");
    lawful.judged(|_| {}).accepted();

    let machine = lawful.machine("build");
    let names = field_names(&lawful);
    let (id, fields) = record_fields(machine);
    assert_eq!(
        initialized(&lawful, machine, fields, &names),
        [
            ("count".to_owned(), String::from("0:u8")),
            ("n".to_owned(), String::from("1:u8")),
        ]
    );
    // The checker judges the clause on the value in the `n` slot: making
    // that value 0 leaves the clause unproved.
    let RecordFieldValue::Scalar { value: n, .. } = fields[1].value else {
        unreachable!()
    };
    let constant = machine
        .operations()
        .find(|operation| {
            operation
                .result
                .scalar()
                .is_some_and(|result| result.id == n)
        })
        .unwrap()
        .id;
    let rejection = lawful
        .judged_in("build", |machine| {
            let OperationKind::IntegerConstant { value } =
                &mut operation_mut(machine, constant).kind
            else {
                unreachable!()
            };
            *value = IntegerValue::Unsigned(0);
        })
        .rejected();
    assert!(
        rejection.unproved.len() == 1 && rejection.unproved[0].starts_with("DataDomain"),
        "{rejection:?}"
    );

    // Handing `n` the operand written for `count` attaches the clause to
    // another value. The checker reads the slot's operand from the
    // construction itself, so `n` holds `count`'s 0 and the clause is
    // unproved.
    let count = fields[0].value.clone();
    let rejection = lawful
        .judged_in("build", |machine| {
            let OperationKind::EstablishRecord { fields } = &mut operation_mut(machine, id).kind
            else {
                unreachable!()
            };
            fields[1].value = count.clone();
        })
        .rejected();
    assert!(
        rejection.unproved.len() == 1 && rejection.unproved[0].starts_with("DataDomain"),
        "{rejection:?}"
    );
}

/// An unclosed predicate names both the literal and the later point that
/// needed its value. An ordinary construction refusal cannot satisfy this.
fn unclosed_at(program: &Program) -> Vec<terminal_check_tables::Construct> {
    use source_compiler::test_support::checking::RouteVerdict;

    let routes = program.judged_all_with_policy(Default::default(), |_| {});
    let Ok(RouteVerdict::Rejected { unproved, .. }) = &routes[0] else {
        panic!("expected an invariant window refusal, got {:?}", routes[0]);
    };
    let uses: Vec<_> = unproved
        .iter()
        .filter_map(|owed| owed.consumed.map(|site| site.at))
        .collect();
    assert!(
        !uses.is_empty(),
        "the predicate failed before its consuming use: {unproved:?}"
    );
    uses
}

/// The same zero operand owes the same predicate on a local and on an
/// assignment destination. A later write must restore it before either
/// observation or normal return, even when the result does not use the local.
#[test]
fn mutable_omission_is_owed_at_the_destination_until_the_predicate_is_restored() {
    for assignment in [false, true] {
        let create = if assignment {
            "let mutable x: Options = Options { n: 1u8 }; x = Options { .. };"
        } else {
            "let mutable x: Options = Options { .. };"
        };
        for (body, succeeds) in [
            ("x.n = 1u8; x.n", true),
            ("let before: u8 = x.n; x.n = 1u8; before", false),
            ("0u8", false),
        ] {
            let program = Program::of(&format!(
                "data Options requires self.n > 0 {{ n: u8; }} machine build() -> u8 {{ {create} {body} }}"
            ));
            if succeeds {
                program.judged(|_| {}).accepted();
            } else {
                unclosed_at(&program);
            }
        }
    }
}

#[test]
fn mutable_omission_must_be_restored_on_every_incoming_path() {
    for (right, accepted) in [("x.n = 2u8;", true), ("", false)] {
        let source = format!(
            "data Options requires self.n > 0 {{ n: u8; }}
            machine build(flag: bool) -> u8 {{
                let mutable x: Options = Options {{ .. }};
                let marker: u8 = match flag {{
                    true -> {{ x.n = 1u8; 0u8 }},
                    false -> {{ {right} 0u8 }},
                }};
                x.n
            }}"
        );
        let program = Program::of(&source);
        if accepted {
            program.judged(|_| {}).accepted();
        } else {
            unclosed_at(&program);
        }
    }
}

#[test]
fn mutable_literal_is_owed_at_its_block_exit() {
    // Both branches continue without carrying the block-local storage.
    // The checker must point to the cleanup on the arm where it went out
    // of scope even though the machine publishes only an unrelated scalar.
    let source = "data Options requires self.n > 0 { n: u8; }
        machine build(flag: bool) -> u8 {
            let marker: u8 = match flag {
                true -> { let mutable x: Options = Options { .. }; 1u8 },
                false -> 2u8,
            };
            marker
        }";
    for declaration in ["Options", "Options [copy]"] {
        let source = source.replace("data Options", &format!("data {declaration}"));
        let program = Program::of(&source);
        let exits = unclosed_at(&program);
        let machine = program.machine("build");
        assert!(
            machine.blocks.iter().any(|block| block
                .terminator
                .successor_edges()
                .iter()
                .any(|(edge, _)| exits.contains(&terminal_check_tables::Construct::Edge(*edge)))),
            "expected the {declaration} block's cleanup edge, got {exits:?}"
        );
    }
}

#[test]
fn mutable_omission_moves_the_predicate_to_the_selected_array_element() {
    for (repair, accepted) in [("items[at].n = 1u8;", true), ("", false)] {
        let source = format!(
            "data Options requires self.n > 0 {{ n: u8; }}
            machine build(at: u64) -> u8 requires at < 2 {{
                let mutable items: [Options; 2] = [Options {{ n: 2u8 }}, Options {{ n: 3u8 }}];
                items[at] = Options {{ .. }};
                {repair}
                items[at].n
            }}"
        );
        let program = Program::of(&source);
        if accepted {
            program.judged(|_| {}).accepted();
        } else {
            unclosed_at(&program);
        }
    }
}

#[test]
fn a_generated_field_default_cannot_initialize_a_second_field_with_the_same_debt() {
    let source = "data Positive [copy] requires self.n > 0 { n: u8; }
        data Pair { first: Positive; second: Positive; }
        machine build() -> u8 {
            let mutable pair: Pair = Pair { first: Positive { n: 2u8 }, .. };
            pair.second.n = 1u8;
            pair.first.n
        }";
    let program = Program::of(source);
    program.judged(|_| {}).accepted();
    let pair = the_operation(
        program.machine("build"),
        |kind| matches!(kind, OperationKind::EstablishRecord { fields } if fields.len() == 2),
    );
    let refusal = program
        .judged_in("build", |machine| {
            let OperationKind::EstablishRecord { fields } =
                &mut operation_mut(machine, pair.id).kind
            else {
                unreachable!()
            };
            fields[0].value = fields[1].value.clone();
        })
        .refused();
    assert!(
        refusal.detail.contains("omitted field initializer"),
        "{refusal:?}"
    );
}

// We test `take`, `write`, and `swap` on placed stable fields and arrays, enforcing per-element occupancy, linear custody, restoration before handback, and independent access permissions.

use super::program;

const PLACED_STABLE_ARRAY_TRANSFER: &str =
    include_str!("../../../fixtures/layout/run/placed_stable_array_transfer/main.omg");
const PLACED_STABLE_TRANSFER: &str =
    include_str!("../../../fixtures/layout/run/placed_stable_transfer/main.omg");

fn assert_refused_without_checker_defect(
    source: &str,
    command: &str,
    expected_reason: &str,
    case_label: &str,
) {
    let (output, report) = program::invoke(source, &[command]);
    assert!(
        !output.status.success(),
        "{case_label} unexpectedly succeeded:\n{report}"
    );
    assert!(
        report
            .to_ascii_lowercase()
            .contains(&expected_reason.to_ascii_lowercase())
            && !report.contains("defect of the checker"),
        "{case_label} did not report `{expected_reason}`:\n{report}"
    );
}

fn placed_linear_declarations(
    type_name: &str,
    fields_declaration: &str,
    field_offsets: &[usize],
    size_fixed: usize,
    observed_fields: &[&str],
) -> String {
    let layout_entries: String = field_offsets
        .iter()
        .enumerate()
        .map(|(field_index, offset)| {
            format!(
                "        entries[{field_index}] = |layout|::FieldEntry {{ key: schema.fields[{field_index}].key, representation: |layout|::FieldPlan::At {{ offset: {offset} }} }};\n"
            )
        })
        .collect();
    let observe_statements: String = observed_fields
        .iter()
        .map(|field_name| {
            format!(
                "        |access|::observe(@mutable plan, |reflect|::field({type_name}::{field_name}),\n\
                 \x20           |layout|::FieldAccess::Stable {{ read: false, take: true, write: true, swap: true, exposure: |layout|::Exposure::Exported }});\n"
            )
        })
        .collect();
    format!(
        "use {{omega}}/language/core/memory/access.omg;\n\
         use {{omega}}/language/core/memory/layout.omg;\n\
         use {{omega}}/language/core/types/reflect.omg;\n\n\
         data Token [linear] {{ id: u64; guard: u64; }}\n\
         machine consume_token(token: Token) {{ let Token {{ id as _, guard as _ }} = move token; }}\n\
         public data {type_name} {{ {fields_declaration} }}\n\
         public domain {type_name}::Placed access {type_name}Access;\n\
         public data {type_name}Storage = |layout|::LayoutStorage<{type_name}, {type_name}Layout>;\n\n\
         public {type_name}Layout satisfies |layout|::Layout<{type_name}> {{\n\
         \x20   machine plan(schema: |layout|::Schema, target: |layout|::LayoutTarget) -> |layout|::LayoutPlan reaches none {{\n\
         \x20       mutable entries: [|layout|::FieldEntry; 64];\n\
         {layout_entries}\
         \x20       |layout|::LayoutPlan {{ entries: entries, entry_count: {}, size_fixed: {size_fixed}, size_is_dynamic: false, align: 8 }}\n\
         \x20   }}\n\
         }}\n\n\
         public {type_name}Access satisfies |layout|::AccessPolicy {{\n\
         \x20   machine plan(schema: |reflect|::TypeSchema) -> |layout|::AccessPlan reaches none {{\n\
         \x20       mutable plan: |layout|::AccessPlan = |access|::new_plan(@schema, |layout|::Issuance::Unrestricted);\n\
         {observe_statements}\
         \x20       plan\n\
         \x20   }}\n\
         }}\n\n",
        field_offsets.len()
    )
}

fn pure_linear_placed_transfer() -> String {
    placed_linear_declarations("Value", "number: Token;", &[0], 16, &["number"])
        + r#"machine main() crashes? Trap {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
    let displaced: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 43, guard: 303 });
    let observed: bool8 = original.id == 17 && original.guard == 101
        && displaced.id == 29 && displaced.guard == 202
        && value.number.id == 43 && value.number.guard == 303;
    consume_token(original);
    consume_token(displaced);
    let Value { number as installed } = move value;
    consume_token(installed);
    transition observed { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#
}

fn placed_linear_array_declarations() -> String {
    placed_linear_declarations("Pair", "tokens: [Token; 2];", &[0], 32, &["tokens"])
}

fn placed_linear_array_program() -> String {
    placed_linear_array_declarations()
        + r#"machine main() crashes? Trap {
    mutable pair: Pair = Pair { tokens: [Token { id: 17, guard: 101 }, Token { id: 31, guard: 202 }] };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken0: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0]);
    let swapped1: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[1], Token { id: 47, guard: 303 });
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0], Token { id: 53, guard: 404 });
    let Pair { tokens } = move pair;
    let final0: Token = move tokens[0];
    let final1: Token = move tokens[1];
    let ok: bool8 = taken0.id == 17 && taken0.guard == 101
        && swapped1.id == 31 && swapped1.guard == 202
        && final0.id == 53 && final0.guard == 404
        && final1.id == 47 && final1.guard == 303;
    consume_token(taken0);
    consume_token(swapped1);
    consume_token(final0);
    consume_token(final1);
    transition ok { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#
}

#[test]
fn placed_stable_take_refill_and_swap_transfer_the_complete_resource() {
    program::assert_silent_return(PLACED_STABLE_TRANSFER);
}

#[test]
fn placed_stable_array_elements_keep_their_own_occupancy() {
    program::assert_silent_return(PLACED_STABLE_ARRAY_TRANSFER);
}

#[test]
fn a_final_swap_keeps_its_lender_live_through_the_access() {
    let (declarations, _) = PLACED_STABLE_ARRAY_TRANSFER
        .split_once("machine main()")
        .unwrap();
    let source = declarations.to_owned()
        + r#"machine main() crashes? Trap {
    mutable value: Value = Value { numbers: [17, 31] };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let displaced: u64 = |layout|::swap::<|layout|::Accessor<u64>, u64>(@mutable view.numbers[1], 47u64);
    transition displaced == 31 { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(&source);
}

#[test]
fn runtime_indexed_lenders_keep_their_existing_scalar_read() {
    let (declarations, _) = PLACED_STABLE_ARRAY_TRANSFER
        .split_once("machine main()")
        .unwrap();
    let source = declarations.to_owned()
        + r#"machine main() crashes? Trap { examine(0u64); }
machine examine(index: u64) requires index < 2u64 crashes? Trap {
    mutable rows: [Value; 2] = [Value { numbers: [2, 3] }, Value { numbers: [5, 7] }];
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable rows[index]);
    let received: u64 = view.numbers[0];
}"#;
    program::assert_check_succeeds(&source);
}

#[test]
fn placed_stable_transfer_refuses_an_empty_field_or_missing_permission() {
    let refill = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });";
    let duplicate = format!(
        "let duplicate: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);\n    drop_token(duplicate);\n    {refill}"
    );
    for (old_fragment, new_fragment, reason) in [
        (
            refill,
            duplicate.as_str(),
            "owned storage is used after its value was transferred or consumed",
        ),
        ("swap: true", "swap: false", "does not permit swap"),
        (
            "swap::<|layout|::Accessor<Token>, Token>",
            "swap::<|layout|::Accessor<Token>, u64>",
            "placed accessor requires Accessor<Value> and its exact value type",
        ),
    ] {
        assert!(PLACED_STABLE_TRANSFER.contains(old_fragment));
        assert_refused_without_checker_defect(
            &PLACED_STABLE_TRANSFER.replace(old_fragment, new_fragment),
            "run",
            reason,
            old_fragment,
        );
    }
}

#[test]
fn placed_swap_and_take_are_independent_permissions() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let swap_only = declarations.replace("take: true, write: true", "take: false, write: false")
        + r#"machine main() crashes? Trap {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    let displaced: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
    let correct: bool8 = displaced.guard == 101 && value.number.guard == 202;
    drop_token(displaced);
    let Value { number as installed } = move value;
    drop_token(installed);
    transition correct { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}"#;
    program::assert_silent_return(&swap_only);
    let take_only = swap_only
        .replace("take: false", "take: true")
        .replace("swap: true", "swap: false");
    assert_refused_without_checker_defect(&take_only, "run", "does not permit swap", "take_only");
}

#[test]
fn placed_stable_write_cannot_discard_an_occupied_resource() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let source = declarations
        .replace("take: true", "take: false")
        .replace("swap: true", "swap: false")
        + r#"machine main() {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(@mutable value);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });
}"#;
    assert_refused_without_checker_defect(
        &source,
        "run",
        "whole-value replacement cannot implicitly discard a linear value",
        "discard_occupied",
    );
}

#[test]
fn placed_take_must_restore_the_lender_before_handback() {
    let (declarations, _) = PLACED_STABLE_TRANSFER.split_once("machine main()").unwrap();
    let source = declarations.to_owned()
        + r#"machine remove_without_refill(value: @mutable Value) -> Token {
    let view: @mutable ValueStorage in Value::Placed = |access|::view_mut::<Value, ValueStorage in Value::Placed>(value);
    |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number)
}
machine main() {
    mutable value: Value = Value { number: Token { id: 17, guard: 101 } };
    let removed: Token = remove_without_refill(@mutable value);
    drop_token(removed);
}"#;
    assert_refused_without_checker_defect(
        &source,
        "run",
        "the place does not hold a value again where the machine returns the borrow",
        "handback_without_refill",
    );
}

#[test]
fn placed_pure_linear_field_take_refill_and_swap_preserve_displaced_resources() {
    program::assert_silent_return(&pure_linear_placed_transfer());
}

#[test]
fn placed_pure_linear_field_rejects_second_take_swap_before_refill_and_leaks() {
    let template = pure_linear_placed_transfer();
    let refill = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });";
    let second_take = format!(
        "let duplicate: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);\n    consume_token(duplicate);\n    {refill}"
    );
    let swap_while_vacant = "let premature: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 29, guard: 202 });\n    consume_token(premature);";
    let overwrite_occupied = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.number, Token { id: 19, guard: 109 });\n    let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);";
    for (case_name, old_fragment, new_fragment, reason) in [
        (
            "second take before refill",
            refill,
            second_take.as_str(),
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "swap before refill",
            refill,
            swap_while_vacant,
            "owned storage is used after its value was transferred or consumed",
        ),
        (
            "overwrite occupied linear field",
            "let original: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.number);",
            overwrite_occupied,
            "whole-value replacement cannot implicitly discard a linear value",
        ),
        (
            "leak taken linear resource",
            "    consume_token(original);\n",
            "",
            "linear",
        ),
        (
            "leak swapped displaced linear resource",
            "    consume_token(displaced);\n",
            "",
            "linear",
        ),
    ] {
        assert!(
            template.contains(old_fragment),
            "case `{case_name}` did not match template"
        );
        assert_refused_without_checker_defect(
            &template.replace(old_fragment, new_fragment),
            "--check",
            reason,
            case_name,
        );
    }
}

#[test]
fn placed_linear_siblings_and_arrays_preserve_displaced_custody_independently() {
    let siblings = placed_linear_declarations(
        "Pair",
        "first: Token; second: Token;",
        &[0, 16],
        32,
        &["first", "second"],
    ) + r#"machine main() crashes? Trap {
    mutable pair: Pair = Pair {
        first: Token { id: 11, guard: 111 },
        second: Token { id: 22, guard: 222 },
    };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken_first: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.first);
    let swapped_second: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.second, Token { id: 33, guard: 333 });
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 44, guard: 444 });
    let swapped_first: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 55, guard: 555 });
    let Pair { first as final_first, second as final_second } = move pair;
    let ok: bool8 = taken_first.id == 11 && taken_first.guard == 111
        && swapped_second.id == 22 && swapped_second.guard == 222
        && swapped_first.id == 44 && swapped_first.guard == 444
        && final_first.id == 55 && final_first.guard == 555
        && final_second.id == 33 && final_second.guard == 333;
    consume_token(taken_first);
    consume_token(swapped_second);
    consume_token(swapped_first);
    consume_token(final_first);
    consume_token(final_second);
    transition ok { true -> done(), false -> wrong() }
    machine done() {}
    machine wrong() crashes Trap { crash Trap; }
}
"#;
    program::assert_silent_return(&siblings);

    let unrefilled_move = siblings
        .replace(
            "    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 44, guard: 444 });\n",
            "",
        )
        .replace(
            "    let swapped_first: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.first, Token { id: 55, guard: 555 });\n",
            "",
        )
        .replace(
            "        && swapped_first.id == 44 && swapped_first.guard == 444\n",
            "",
        )
        .replace("    consume_token(swapped_first);\n", "");
    assert_refused_without_checker_defect(
        &unrefilled_move,
        "--check",
        "decomposition source is not a complete live value",
        "unrefilled_move",
    );

    let array_program = placed_linear_array_program();
    program::assert_silent_return(&array_program);

    let refill_first_slot = "|layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0], Token { id: 53, guard: 404 });";
    let duplicate_first_slot = format!(
        "let duplicate0: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[0]);\n    consume_token(duplicate0);\n    {refill_first_slot}"
    );
    assert_refused_without_checker_defect(
        &array_program.replace(refill_first_slot, &duplicate_first_slot),
        "--check",
        "owned storage is used after its value was transferred or consumed",
        "duplicate_array_take",
    );
}

#[test]
fn placed_linear_transfers_restore_the_runtime_selected_element() {
    let source = placed_linear_array_declarations()
        + r#"machine examine(index: u64, wanted: u64, guard: u64) requires index < 2u64 crashes? Trap {
    mutable pair: Pair = Pair { tokens: [Token { id: 17, guard: 101 }, Token { id: 31, guard: 202 }] };
    let view: @mutable PairStorage in Pair::Placed = |access|::view_mut::<Pair, PairStorage in Pair::Placed>(@mutable pair);
    let taken: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index]);
    |layout|::write::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index], Token { id: 47, guard: 303 });
    let swapped: Token = |layout|::swap::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index], Token { id: 53, guard: 404 });
    let Pair { tokens } = move pair;
    let first_final: Token = move tokens[0];
    let second_final: Token = move tokens[1];
    let correct: bool8 = taken.id == wanted && taken.guard == guard && swapped.id == 47 && swapped.guard == 303
        && ((index == 0u64 && first_final.id == 53 && first_final.guard == 404 && second_final.id == 31 && second_final.guard == 202)
            || (index == 1u64 && second_final.id == 53 && second_final.guard == 404 && first_final.id == 17 && first_final.guard == 101));
    consume_token(taken);
    consume_token(swapped);
    consume_token(first_final);
    consume_token(second_final);
    transition correct { true -> done(), false -> bad() }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
machine main() crashes? Trap { examine(0u64, 17u64, 101u64); examine(1u64, 31u64, 202u64); }
"#;
    program::assert_silent_return(&source);

    let take_statement = "let taken: Token = |layout|::take::<|layout|::Accessor<Token>, Token>(@mutable view.tokens[index]);";
    let twice = source.replace(
        take_statement,
        &format!(
            "{take_statement}\n    {}\n    consume_token(duplicate);",
            take_statement.replace("let taken:", "let duplicate:")
        ),
    );
    assert_refused_without_checker_defect(
        &twice,
        "--check",
        "owned storage is used after its value was transferred or consumed",
        "runtime_index_double_take",
    );
}

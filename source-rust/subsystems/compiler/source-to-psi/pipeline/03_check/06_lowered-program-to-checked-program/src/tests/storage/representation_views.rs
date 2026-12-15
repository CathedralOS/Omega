//! `view as @[T]` re-views the complete window of an existing shared view as
//! another element representation.
//!
//! byte_views.md, "Collection view establishment", `WholeRepresentation`:
//! source and target elements have total, padding-free representations, the
//! target elements exactly tile each source element, and the shared result
//! has `source_length * source_stride / target_stride` elements. A separate
//! obligation proves that count fits `u64`, and the region supplies no
//! mutable access. So a program may read an `@[i32]` as its bytes, learns
//! the byte view's exact length, and still owes the count bound; a target
//! that does not tile the source, a padded element, and a mutable re-view
//! are refused.

use crate::tests::*;

/// `accepted`, `rejected` with what the program could not establish, or
/// `not supported: ` and the refusal's text.
fn verdict(body: &str) -> String {
    match crate::tests::entryless::judged(body, false) {
        RouteVerdict::Accepted(_) => "accepted".to_owned(),
        RouteVerdict::Rejected { .. } => "rejected".to_owned(),
        RouteVerdict::FallBack(refusal) => format!("not supported: {}", refusal.detail),
        other => panic!("{other:?}"),
    }
}

/// The program is refused for `detail`, in whichever machine forms the view.
fn refused(body: &str, detail: &str) {
    match crate::tests::entryless::judged(body, false) {
        RouteVerdict::Rejected { violations, .. }
            if violations
                .iter()
                .any(|violation| violation.statement.starts_with(detail)) => {}
        RouteVerdict::FallBack(refusal) if refusal.detail.starts_with(detail) => {}
        other => panic!("expected refusal starting with `{detail}`, got {other:?}"),
    }
}

#[test]
fn a_deferred_recast_can_test_its_field_before_passing_the_whole_value() {
    let source = r#"
data Packet [copy] requires self.count >= 42u32 { count: u32; }
machine consume(packet: @Packet) -> u32 { packet.count }
machine read_count(word: @mutable [u32; 1]) -> u32 {
    let view: @mutable Packet = @mutable word as @mutable Packet;
    transition view.count >= 42u32 {
        true -> consume(view),
        false -> 0u32
    }
}
"#;
    assert_eq!(verdict(source), "accepted");
    for guard in ["true", "view.count >= 41u32"] {
        let unchecked = source.replace("view.count >= 42u32", guard);
        let unchecked = crate::tests::entryless::judged(&unchecked, false);
        assert!(
            matches!(&unchecked, RouteVerdict::Rejected { unestablished, .. }
                if unestablished.iter().any(|failure| failure.detail.contains("unestablished recast target"))),
            "the reference escaped with guard {guard}: {unchecked:?}"
        );
    }
    let overwritten = source.replace("consume(view)", "{ view.count = 41u32; consume(view) }");
    assert_eq!(verdict(&overwritten), "rejected");
}

#[test]
fn an_exclusive_recast_can_return_plain_storage_while_its_target_is_still_unestablished() {
    let source = |body: &str| {
        format!(
            r#"
data Packet [copy] requires self.count >= 42u32 {{ count: u32; }}
machine consume(p: @Packet) -> u32 {{ p.count }}
machine write_back(word: @mutable [u32; 1], payload: u32) {{
    let view: @mutable Packet = @mutable word as @mutable Packet;
    {body}
}}
"#
        )
    };
    assert_eq!(verdict(&source("view.count = payload;")), "accepted");
    let judge = |body| crate::tests::entryless::judged(&source(body), false);
    let escaped = judge("view.count = payload; let x: u32 = consume(view);");
    assert!(
        matches!(&escaped, RouteVerdict::Rejected { unestablished, .. }
        if unestablished.iter().any(|failure| failure.detail.contains("unestablished recast target"))),
        "{escaped:?}"
    );

    // Both a restoring write and a guarded use can establish the whole value.
    // At a join, one established arrival is enough to require restoration.
    for established in [
        "view.count = 42u32;",
        "let x: u32 = match view.count >= 42u32 { true -> consume(view), _ -> 0u32 };",
    ] {
        let broken = crate::tests::entryless::judged(
            &source(&format!("{established} view.count = payload;")),
            false,
        );
        assert!(
            matches!(&broken, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|row| row.consumed.is_some() && matches!(row.kind, ObligationKind::DataDomain { .. }))),
            "{broken:?}"
        );
    }
}

#[test]
fn a_write_only_recast_of_a_fresh_mutable_scalar_keeps_the_original_backing() {
    let source = r#"
data Packet [copy] requires count >= 5 { count: u8; }
machine initialize() -> u8 {
    mutable byte: u8 = 0u8;
    let view: @write Packet = @mutable byte as @write Packet;
    $view = Packet { count: 6u8 };
    byte
}
"#;
    let run = |program: &str| {
        let entry = r#"
machine entry() crashes? Trap {
    transition initialize() == 6u8 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
        assert_eq!(
            crate::tests::stored_references::run(&format!("{program}{entry}")),
            Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )),
            "{program}"
        );
    };
    run(source);
    run(&source.replace("@mutable byte", "@write byte"));
    let field = source.replace("$view = Packet { count: 6u8 };", "view.count = 6u8;");
    run(&field);
    run(&field.replace("@mutable byte", "@write byte"));
    run(&field.replace("@write Packet", "@mutable Packet"));
    assert_eq!(
        verdict(&field.replace("view.count =", "byte = 1u8; view.count =")),
        "rejected"
    );
    run(&source.replace("Packet [copy]", "Packet"));
    run(&source
        .replace("byte: u8 = 0u8", "byte: [u8; 1] = [0]")
        .replace("    byte\n", "    byte[0]\n"));
    run(&format!(
        "data Back {{ item: u8; }}\n{}",
        source
            .replace("byte: u8 = 0u8", "byte: Back = Back { item: 0u8 }")
            .replace("    byte\n", "    byte.item\n")
    ));
    assert_eq!(verdict(&source.replace("6u8", "3u8")), "rejected");
    assert_eq!(
        verdict(&source.replace("$view =", "byte = 1u8; $view =")),
        "rejected"
    );
    refused(
        &source.replace("    byte\n", "    view.count\n"),
        "cannot read stored contents through write-only access",
    );
    refused(
        &source.replace("@mutable byte", "@byte"),
        "the caller lends only immutable access",
    );
    refused(
        &source
            .replace("count: u8", "count: u16")
            .replace("6u8", "6u16"),
        "source and target types are not representation-compatible",
    );
}

#[test]
fn a_saved_scalar_loan_keeps_its_physical_backing_across_a_record_recast() {
    let source = r#"
data Packet [copy] requires count >= 5 { count: u8; }
machine initialize() -> u8 {
    mutable byte: u8 = 0u8;
    let parent: @mutable u8 = @mutable byte;
    let view: @write Packet = parent as @write Packet;
    $view = Packet { count: 6u8 };
    byte
}
"#;
    let run = |program: &str| {
        let entry = r#"
machine entry() crashes? Trap {
    transition initialize() == 6u8 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
        assert_eq!(
            crate::tests::stored_references::run(&format!("{program}{entry}")),
            Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )),
            "{program}"
        );
    };
    run(source);
    run(&source.replace("@write Packet", "@mutable Packet"));
    run(&source.replace("parent as", "@write $parent as"));
    run(&source.replace("    byte\n", "    $parent\n"));
    run(&source.replace("let view:", "$parent = 1u8; let view:"));
    run(&format!(
        "data Back {{ item: u8; }}\n{}",
        source
            .replace("byte: u8 = 0u8", "byte: Back = Back { item: 0u8 }")
            .replace("@mutable byte;", "@mutable byte.item;")
            .replace("    byte\n", "    byte.item\n")
    ));
    run(&source
        .replace(" requires count >= 5", "")
        .replace("= 0u8", "= 6u8")
        .replace("@write Packet", "@Packet")
        .replace(
            "    $view = Packet { count: 6u8 };\n    byte",
            "    view.count",
        ));
    for write in ["byte = 1u8;", "$parent = 1u8;"] {
        assert_eq!(
            verdict(&source.replace("$view =", &format!("{write} $view ="))),
            "rejected"
        );
    }
    assert_eq!(verdict(&source.replace("6u8", "2u8")), "rejected");
    refused(
        &source
            .replace("count: u8", "count: u16")
            .replace("6u8", "6u16"),
        "source and target types are not representation-compatible",
    );
}

#[test]
fn call_contracts_observe_the_bits_of_a_known_float() {
    for (float, integer, raw, call) in [
        ("f32", "u32", "0x3f800000", "check($(@value as @u32));"),
        (
            "f64",
            "u64",
            "0x3ff0000000000000",
            "let observed: u64 = $(@value as @u64); check(observed);",
        ),
    ] {
        let program = |bits: &str| {
            format!(
                r#"
machine check(bits: {integer}) requires bits == {bits}{integer} {{}}
machine main() {{
    let value: {float} = 1.0{float};
    {call}
}}
"#
            )
        };
        assert_eq!(verdict(&program(raw)), "accepted");
        assert_eq!(verdict(&program("0")), "rejected");
    }
}

#[test]
fn a_known_float_read_through_an_integer_view_keeps_its_bits() {
    for (float, integer, raw) in [
        ("f32", "u32", "0x3f800000"),
        ("f64", "u64", "0x3ff0000000000000"),
    ] {
        let source = format!(
            r#"
machine main() crashes? Trap {{
    let value: {float} = 1.0{float};
    match $(@value as @{integer}) == {raw}{integer} {{
        true -> {{}},
        false -> {{ crash Trap; }}
    }}
}}
"#
        );
        assert_eq!(verdict(&source), "accepted", "{source}");
    }
}

#[test]
fn signed_view_writes_preserve_the_unsigned_backing_bits() {
    let saved = r#"
machine entry() crashes? Trap {
    mutable byte: u8 = 0u8;
    let parent: @mutable u8 = @mutable byte;
    let view: @mutable i8 = parent as @mutable i8;
    $view = -1i8;
    transition byte == 255u8 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    let direct = saved
        .replace("    let parent: @mutable u8 = @mutable byte;\n", "")
        .replace("parent as", "@mutable byte as");
    for program in [saved, &direct] {
        assert_eq!(
            crate::tests::stored_references::run(program),
            Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )),
            "{program}"
        );
    }
}

#[test]
fn moving_a_scalar_reference_preserves_its_view_and_live_loans() {
    let program = |body: &str| {
        format!(
            r#"
machine initialize() -> u8 {{
    mutable byte: u8 = 0u8;
    let parent: @mutable u8 = @mutable byte;
    {body}
    $saved
}}
"#
        )
    };
    let transfer = "let saved: @mutable u8 = move parent;";
    let view = "let view: @mutable i8 = parent as @mutable i8;";
    let saved_view = "let view: @mutable i8 = saved as @mutable i8;";
    let write = "$view = -1i8;";
    let before = program(&format!("{transfer} {saved_view} {write}"));
    let during = program(&format!("{view} {transfer} {write}"));
    let after = program(&format!("{view} {write} {transfer}"));
    let twice = program(&format!(
        "let first: @mutable u8 = move parent; let saved: @mutable u8 = move first; {saved_view} {write}"
    ));
    let implicit = before.replace("move parent", "parent");
    for valid in [&before, &implicit, &twice, &during, &after] {
        assert_eq!(verdict(valid), "accepted", "{valid}");
    }
    for program in [&before, &during] {
        for conflict in ["let old: u8 = $saved;", "$saved = 1u8;"] {
            let invalid = program.replace("$view =", &format!("{conflict} $view ="));
            assert_eq!(verdict(&invalid), "rejected", "{invalid}");
        }
    }
    assert_eq!(
        verdict(&before.replace("saved as", "parent as")),
        "rejected"
    );
    refused(
        &before.replace("i8", "i16"),
        "source and target types are not representation-compatible",
    );
}

#[test]
fn chained_scalar_views_release_each_parent_at_the_last_use() {
    let source = r#"
machine initialize() -> u8 {
    mutable byte: u8 = 0u8;
    let parent: @mutable u8 = @mutable byte;
    let view: @mutable i8 = parent as @mutable i8;
    let second: @mutable u8 = view as @mutable u8;
    $second = 6u8;
    $parent
}
"#;
    let write = "$second = 6u8;";
    for body in [
        write,
        "$second = 4u8; $view = 6i8;",
        "let third: @mutable i8 = second as @mutable i8; $third = 6i8;",
    ] {
        assert_eq!(verdict(&source.replace(write, body)), "accepted", "{body}");
    }
    let moved = source
        .replace(
            "let second:",
            "let saved: @mutable i8 = move view; let second:",
        )
        .replace("view as", "saved as");
    assert_eq!(verdict(&moved), "accepted");
    for conflict in ["$view = 4i8;", "$parent = 4u8;"] {
        let invalid = source.replace(write, &format!("{conflict} {write}"));
        assert_eq!(verdict(&invalid), "rejected", "{conflict}");
    }
    let wider = source.replace(
        "@mutable u8 = view as @mutable u8",
        "@mutable u16 = view as @mutable u16",
    );
    for usage in ["$second = 6u16;", "let read: u16 = $second;", ""] {
        let invalid = wider.replace(write, usage);
        let judged = crate::tests::entryless::judged(&invalid, false);
        let RouteVerdict::Rejected { violations, .. } = judged else {
            panic!("expected a width error with '{usage}', got {judged:?}");
        };
        assert_eq!(violations.len(), 1, "{usage}: {violations:?}");
        let problem = &violations[0];
        assert!(
            problem
                .statement
                .starts_with("source and target types are not representation-compatible"),
            "{usage}: {problem:?}"
        );
        let span = problem.site.expect("the recast site").span;
        assert_eq!(span.start, invalid.rfind("as @mutable u16").unwrap());
    }
}

#[test]
fn a_record_view_of_a_scalar_field_needs_no_other_scalar_loan() {
    let source = r#"
data Back { before: u8; item: u8; after: u8; }
data Packet [copy] requires count >= 5 { count: u8; }
machine entry() crashes? Trap {
    mutable bytes: Back = Back { before: 9u8, item: 0u8, after: 13u8 };
    let view: @write Packet = @write bytes.item as @write Packet;
    $view = Packet { count: 6u8 };
    transition bytes.before == 9u8 && bytes.item == 6u8 && bytes.after == 13u8 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    let run = |program: &str| {
        assert_eq!(
            crate::tests::stored_references::run(program),
            Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
                terminal_interpreter::TerminalExecutionResult::Unit
            )),
            "{program}"
        );
    };
    run(source);
    run(&source.replace("@write", "@mutable"));
    run(&source.replace("u8", "u32"));
    run(&source.replace("$view = Packet { count: 6u8 };", "view.count = 6u8;"));
    run(&source
        .replace(" requires count >= 5", "")
        .replace("item: 0u8", "item: 6u8")
        .replace("@write ", "@")
        .replace("$view = Packet { count: 6u8 };", "")
        .replace("bytes.item == 6u8", "view.count == 6u8"));
    assert_eq!(
        verdict(&source.replace("$view =", "bytes.item = 1u8; $view =")),
        "rejected"
    );
    refused(
        &source
            .replace("count: u8", "count: u16")
            .replace("count: 6u8", "count: 6u16"),
        "source and target types are not representation-compatible",
    );
}

#[test]
fn a_record_store_merges_both_bytes_of_one_projected_field() {
    let source = r#"
data Back { before: u16; item: u16; after: u16; }
data Packet [copy] { low: u8; high: u8; }
machine entry() crashes? Trap {
    mutable word: Back = Back { before: 29u16, item: 65535u16, after: 73u16 };
    let view: @write Packet = @write word.item as @write Packet;
    $view = Packet { low: 6u8, high: 7u8 };
    transition word.before == 29u16 && word.item == 1798u16 && word.after == 73u16 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
}

#[test]
fn a_whole_record_store_merges_nested_fields_in_one_scalar_cell() {
    let source = r#"
data Counter [copy] { count: u8; }
data Packet [copy] { inner: Counter; other: u8; }
machine entry() crashes? Trap {
    mutable word: u16 = 65535u16;
    let view: @write Packet = @mutable word as @write Packet;
    $view = Packet { inner: Counter { count: 6u8 }, other: 7u8 };
    transition word == 1798u16 {
        true -> finish(),
        _ -> failed()
    }
    machine finish() {}
    machine failed() crashes? Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );
}

#[test]
fn scalar_reference_recasts_keep_their_backing_and_presented_fields() {
    let source = r#"
data Envelope [copy] { before: u64; bits: u64; after: u64; }
data SignedWord [copy] { value: i64; }
machine signed(initial: u64) -> i64 {
    mutable bits: u64 = initial;
    let value: @i64 = @bits as @i64;
    $value
}
machine unsigned(bits: i64) -> u64 {
    let value: @u64 = @bits as @u64;
    $value
}
machine overwrite(bits: @mutable u64) { $bits = 0u64; }
machine entry() crashes? Trap {
    let bits: u64 = 18446744073709551615u64;
    let envelope: Envelope = Envelope { before: 11u64, bits: bits, after: 37u64 };
    let scalar: @i64 = @envelope.bits as @i64;
    let word: @SignedWord = @envelope.bits as @SignedWord;
    transition signed(bits) == -1i64 && unsigned(-1i64) == bits
        && $scalar == -1i64 && word.value == -1i64
        && envelope.before == 11u64 && envelope.after == 37u64 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    let judge_source = |program: &str| {
        let typed = crate::tests::boundary_calls::typed(program);
        let entry = crate::tests::boundary_calls::entry(&typed);
        judge(crate::lowering::elaborate_for(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        ))
    };
    let accepted = match judge_source(source) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        verdict => panic!("same-width scalar recasts must be accepted: {verdict:?}"),
    };
    accepted.publish_invocation().unwrap();
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );

    // A shared representation still freezes the original storage. Changing
    // the spelling of its scalar carrier cannot permit an overlapping write.
    let competing = source.replace(
        "let value: @i64 = @bits as @i64;",
        "let value: @i64 = @bits as @i64; overwrite(@mutable bits);",
    );
    let refused = judge_source(&competing);
    assert!(
        matches!(&refused, Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()),
        "a competing write while a shared scalar recast is live must reject: {refused:?}"
    );
}

#[test]
fn shared_scalar_recasts_of_fields_and_borrowed_scalars_read_and_return_views() {
    let source = r#"
data Cell [copy] { head: u8; other: u8; }
machine read_field(cell: @Cell) -> i8 {
    let seen: @i8 = @cell.other as @i8;
    $seen
}
machine view_field(cell: @Cell) -> @i8 {
    @cell.other as @i8
}
machine view_byte(byte: @u8) -> @i8 {
    byte as @i8
}
machine flag_byte(flag: @bool) -> u8 {
    let seen: @u8 = flag as @u8;
    $seen
}
machine entry() crashes? Trap {
    let cell: Cell = Cell { head: 1u8, other: 255u8 };
    let local_seen: @i8 = @cell.other as @i8;
    let from_field: @i8 = view_field(@cell);
    let byte: u8 = 254u8;
    let from_byte: @i8 = view_byte(@byte);
    let flag: bool = true;
    transition read_field(@cell) == -1i8
        && $local_seen == -1i8
        && $from_field == -1i8
        && $from_byte == -2i8
        && flag_byte(@flag) == 1u8 {
        true -> done(),
        false -> bad()
    }
    machine done() {}
    machine bad() crashes Trap { crash Trap; }
}
"#;
    assert_eq!(
        crate::tests::stored_references::run(source),
        Ok(terminal_interpreter::TerminalExecutionStatus::Complete(
            terminal_interpreter::TerminalExecutionResult::Unit
        ))
    );

    // Negative twins: every u8 representation is not a valid bool, so an
    // unproved `@bool` recast of a `u8` field or borrowed `u8` must be refused.
    let unproved_field_bool = r#"
data Cell [copy] { other: u8; }
machine view_bool(cell: @Cell) -> bool {
    let seen: @bool = @cell.other as @bool;
    $seen
}
"#;
    assert_ne!(
        verdict(unproved_field_bool),
        "accepted",
        "an unproved @u8 -> @bool field recast must never be accepted"
    );

    let unproved_byte_bool = r#"
machine view_bool(byte: @u8) -> @bool {
    byte as @bool
}
"#;
    assert_ne!(
        verdict(unproved_byte_bool),
        "accepted",
        "an unproved @u8 -> @bool parameter recast must never be accepted"
    );

    // Negative twin: a returned scalar recast still freezes its source storage.
    let competing = r#"
data Cell [copy] { head: u8; other: u8; }
machine view_field(cell: @Cell) -> @i8 { @cell.other as @i8 }
machine clobber(cell: @mutable Cell) { cell.other = 0u8; }
machine entry() -> i8 {
    mutable cell: Cell = Cell { head: 1u8, other: 255u8 };
    let view: @i8 = view_field(@cell);
    clobber(@mutable cell);
    $view
}
"#;
    assert_eq!(verdict(competing), "rejected");
}

#[test]
fn a_shared_call_can_retain_a_domain_of_the_actual_place() {
    let source = |domains: &str| {
        format!(
            "data Reading {{ amount: u32; }}
domain Reading::Seen;
domain Reading::Sealed;
machine look(x: @Reading in Reading::Seen) -> u32 {{ x.amount }}
machine sample(x: Reading in {domains}) -> u32 {{ look(@x as @Reading in Reading::Seen) }}"
        )
    };
    assert_eq!(
        verdict(&source("Reading::Seen & Reading::Sealed")),
        "accepted"
    );
    refused(
        &source("Reading::Sealed"),
        "shared storage view requires an established domain on the same carrier",
    );
}

#[test]
fn a_shared_view_is_read_as_the_elements_that_tile_it() {
    // An `i32` holds four bytes, so sixteen words are sixty-four bytes.
    let bytes = |bound: u64| {
        format!(
            "machine bytes_of(words: @[i32]) requires words.length <= 16 {{
    let bytes: @[u8] = words as @[u8];
    take(bytes);
}}
machine take(bytes: @[u8]) requires bytes.length <= {bound} {{ }}"
        )
    };
    assert_eq!(verdict(&bytes(64)), "accepted");
    // The re-view passes straight to a slice parameter as well.
    assert_eq!(
        verdict(
            "machine bytes_of(words: @[i32]) requires words.length <= 16 { take(words as @[u8]); }
machine take(bytes: @[u8]) requires bytes.length <= 64 { }"
        ),
        "accepted"
    );
    // Sixty-three bytes would be a view shorter than its window.
    assert_eq!(verdict(&bytes(63)), "rejected");
    // A padding-free record is tiled by its leaves as well.
    assert_eq!(
        verdict(
            "data Pair { low: u16; high: u16; }
machine halves(pairs: @[Pair]) requires pairs.length <= 8 {
    let halves: @[u16] = pairs as @[u16];
    take(halves);
}
machine take(halves: @[u16]) requires halves.length <= 16 { }"
        ),
        "accepted"
    );
}

#[test]
fn the_converted_count_must_fit_u64() {
    let program = |requires: &str| {
        format!(
            "machine bytes_of(words: @[i32]) -> u64 {requires} {{
    let bytes: @[u8] = words as @[u8];
    bytes.length
}}"
        )
    };
    // A bounded word count has a byte count that fits.
    assert_eq!(verdict(&program("requires words.length <= 16")), "accepted");
    // Nothing bounds the word count, so four bytes per word may overflow.
    assert_eq!(verdict(&program("")), "rejected");
}

#[test]
fn an_equal_width_integer_view_reads_the_held_value_when_it_fits() {
    // A `u64` read through an `@i64` view is the same number whenever it fits
    // `i64`, so a caller that knows the bits learns the read value.
    let program = |requires: &str| {
        format!(
            "machine needs(v: i64) -> i64 requires v != 0 {{ (v) }}
machine read_bits(value: u64) -> i64 {requires} {{
    let view: @i64 = @value as @i64;
    let observed: i64 = $view;
    needs(observed)
}}"
        )
    };
    assert_eq!(verdict(&program("requires value == 7")), "accepted");
    // Zero bits read as zero.
    assert_eq!(verdict(&program("requires value == 0")), "rejected");
    // Nothing about the bits is known.
    assert_eq!(verdict(&program("")), "rejected");
}

#[test]
fn a_re_view_that_does_not_tile_or_writes_is_refused() {
    const UNTILED: &str =
        "a whole-representation view whose target elements do not exactly tile its source elements";
    // One `u16` cannot hold a whole `u32`.
    refused(
        "machine widen(halves: @[u16]) requires halves.length <= 8 {
    let words: @[u32] = halves as @[u32];
}",
        UNTILED,
    );
    // Padding bytes have no valid byte value to read.
    refused(
        "data Padded { tag: u8; value: u32; }
machine bytes_of(rows: @[Padded]) requires rows.length <= 8 {
    let bytes: @[u8] = rows as @[u8];
}",
        UNTILED,
    );
    // A mutable re-view would also owe that every written element leaves
    // the source valid; nothing establishes that, so even bytes re-viewed
    // as bytes are refused when the view writes.
    refused(
        "machine scribble(bytes: @mutable [u8]) {
    let same: @mutable [u8] = bytes as @mutable [u8];
}",
        "exclusive storage view without establishment and handback evidence",
    );
}

/// A window of a mutable byte parameter, handed to a shared parameter, reads
/// those bytes as the parameter's own measurement does (the standard
/// library's POSIX write path does this with `buffer[0..count]`).
#[test]
fn a_window_of_a_mutable_byte_parameter_is_lent_for_reading() {
    let program = |requires: &str| {
        format!(
            "machine send(bytes: @[u8]) -> u64 {{ bytes.length }}
machine write(buffer: @mutable [u8], count: u64) -> u64 {requires} {{
    send(buffer[0..count])
}}"
        )
    };
    assert_eq!(
        verdict(&program("requires count <= buffer.length")),
        "accepted"
    );
    // Without the bound the window may end past the bytes it views.
    assert_eq!(verdict(&program("")), "rejected");
}

#[test]
fn a_borrowed_record_buffer_can_be_recast_as_a_whole() {
    let source = r#"
data Word [copy] { value: u64; }
data Receiver [copy] {
    prefix: u64;
    stat_buf: [u8; 8];
}

machine read_word(receiver: @Receiver) -> u64 {
    let word: @Word = @receiver.stat_buf as @Word;
    word.value
}

machine entry() crashes? Trap {
    let receiver: Receiver = Receiver { prefix: 0, stat_buf: [42, 0, 0, 0, 0, 0, 0, 0] };
    let value: u64 = read_word(@receiver);
    transition value == 42 { true -> done(), false -> fail() }
    machine done() {}
    machine fail() crashes Trap { crash Trap; }
}
"#;
    let judge_source = |program: &str| {
        let typed = crate::tests::boundary_calls::typed(program);
        let entry = crate::tests::boundary_calls::entry(&typed);
        let elaboration = crate::lowering::elaborate_for(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[],
                source_provenance::DependencyScope::Product,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap();
        judge(Ok(elaboration))
    };
    let accepted = match judge_source(source) {
        Ok(RouteVerdict::Accepted(accepted)) => accepted,
        verdict => panic!("the field occupies the complete aligned region: {verdict:?}"),
    };
    accepted.publish_invocation().unwrap();

    // One borrowed byte does not grant access to its siblings.
    let single_byte = source.replace("@receiver.stat_buf as", "@receiver.stat_buf[0] as");
    // The root is still aligned to eight, but the buffer now begins at byte nine.
    let unaligned = source
        .replace("    prefix: u64;", "    prefix: u64;\n    tag: u8;")
        .replace("prefix: 0, stat_buf", "prefix: 0, tag: 0, stat_buf");
    // Stronger address alignment cannot make padding readable.
    let padded = source
        .replace(
            "data Receiver [copy]",
            "data Padded [copy] { tag: u8; value: u32; }\ndata Receiver [copy]",
        )
        .replace("stat_buf: [u8; 8]", "stat_buf: Padded")
        .replace("[42, 0, 0, 0, 0, 0, 0, 0]", "Padded { tag: 42, value: 0 }");
    let refused = judge_source(&single_byte);
    assert!(
        format!("{refused:?}").contains("views only that element"),
        "{refused:?}"
    );
    for program in [unaligned, padded] {
        let refused = judge_source(&program);
        assert!(
            format!("{refused:?}").contains("are not representation-compatible"),
            "{refused:?}"
        );
    }
}

#[test]
fn representation_target_constraints_must_be_established() {
    let source = |predicate: &str| {
        format!(
            "data Target {predicate} {{ value: i32; }}
machine reinterpret(words: @[i32]) requires words.length <= 8 {{
    let values: @[Target] = words as @[Target];
    take(values);
}}
machine take(values: @[Target]) {{ }}"
        )
    };
    assert_eq!(verdict(&source("")), "accepted");
    refused(
        &source("requires value > 0"),
        "an array view without plain element storage and unclaimed backing",
    );
}

#[test]
fn representation_byte_target_keeps_canonical_element_identity() {
    let source = "data ByteBox { value: u8; }
machine retain(value: ByteBox) -> u8 { value.value }
machine bytes_of(words: @[i32]) requires words.length <= 8 {
    let bytes: @[u8] = words as @[u8];
    take(bytes);
}
machine take(bytes: @[u8]) { }";
    let typed = crate::prepare_fixture(crate::tests::boundary_calls::typed(source));
    let terminal_check_tables::compilation::TerminalCompilation::Prepared(prepared) =
        crate::lowering::prepare_compilation(
            &typed,
            crate::lowering::Compilation {
                declaration_metadata: &[],
                entries: &[],
                subjects: &[None],
                purpose: source_provenance::DependencyScope::Product,
                selected: &[],
                calling: None,
                providers: None,
                bindings: &[],
                supplies: &[],
            },
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to checker input")
        .program
    else {
        panic!("the original source must prepare its ordinary checking closure");
    };
    let mut changed = prepared.closure.expect("the original source elaborates");
    let RouteVerdict::Accepted(accepted) = judge(Ok(changed.clone())).unwrap() else {
        panic!("the canonical byte view must be accepted before the mutation");
    };
    let publication = accepted
        .publish_invocation()
        .expect("the original view publishes");
    terminal_codec::EvidenceSealValidator::new(
        publication.artifact.view().module(),
        &publication.seals.seals,
    )
    .validate_all()
    .expect("the original element owns its count evidence");
    let mut wrappers = changed
        .module
        .types
        .structural_types
        .iter()
        .filter_map(|row| {
            let terminal_psi::StructuralTypeShape::Record { fields, .. } = &row.shape else {
                return None;
            };
            let [field] = fields.as_slice() else {
                return None;
            };
            let terminal_psi::StructuralFieldType::Scalar(ScalarType::Integer(integer)) =
                field.field_type
            else {
                return None;
            };
            (integer.bits() == Some(8) && integer.sign() == IntegerSign::Unsigned).then_some(row.id)
        });
    let wrapper = wrappers
        .next()
        .expect("the source retains its ByteBox declaration");
    assert!(
        wrappers.next().is_none(),
        "the wrapper declaration is unique"
    );
    let alter_element = |module: &mut terminal_psi::TerminalModule| {
        let mut formations = module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .filter(|operation| {
                matches!(
                    operation.kind,
                    terminal_psi::OperationKind::EstablishElementView {
                        region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                        ..
                    }
                )
            });
        let formation = formations.next().expect("the original source has its view");
        assert!(
            formations.next().is_none(),
            "the source has exactly one view"
        );
        let terminal_psi::OperationKind::EstablishElementView { element, .. } = &mut formation.kind
        else {
            unreachable!()
        };
        *element = wrapper;
    };
    alter_element(&mut changed.module);
    let mut received = publication.artifact.view().module().clone();
    alter_element(&mut received);
    let changed_evidence =
        terminal_codec::EvidenceSealValidator::new(&received, &publication.seals.seals)
            .validate_all();
    let checked = judge(Ok(changed));
    assert!(
        matches!(
            changed_evidence,
            Err(terminal_codec::EvidenceSealValidationError::SealMismatch { .. })
        ),
        "the wrapper must not own the canonical byte element's evidence: {changed_evidence:?}"
    );
    match checked {
        Err(refusal) => {
            assert_eq!(refusal.reason, RefusalReason::ForeignIdentity);
            assert!(
                refusal
                    .detail
                    .contains("a byte view re-views elements that are not bytes"),
                "{}",
                refusal.detail
            );
        }
        Ok(RouteVerdict::Accepted(_)) => {
            panic!("a nominal byte wrapper must not authenticate the canonical u8 element")
        }
        Ok(other) => panic!("the altered element has a different verdict: {other:?}"),
    }
}

/// recasts.md, "Slices and fixed-array references": `@bytes[1..3] as @Pair`
/// names the window the view covers. The window of an owned array becomes one
/// shared loan whose reference starts at byte 1, so a write inside it while
/// the view lives conflicts, and a window that does not match the target's
/// size is the author's error.
#[test]
fn a_literal_window_of_an_owned_array_recasts_to_a_record_of_its_size() {
    let source = |window: &str, write: &str| {
        format!(
            r#"
data Pair [copy] {{ first: u8; second: u8; }}
machine probe() -> bool {{
    mutable bytes: [u8; 4] = [11u8, 23u8, 37u8, 41u8];
    let view: @Pair = @bytes[{window}] as @Pair;
    {write}
    view.first == 23u8 && view.second == 37u8
}}"#
        )
    };
    assert_eq!(verdict(&source("1..3", "")), "accepted");
    assert_eq!(verdict(&source("1..3", "bytes[2] = 99u8;")), "rejected");
    let misfit = verdict(&source("1..4", ""));
    assert!(
        misfit == "rejected" || misfit.contains("recast window"),
        "{misfit}"
    );
}

#[test]
fn recasting_a_fixed_array_window_retains_its_extent_and_exclusive_loan() {
    let source = r#"
machine probe() -> u8 {
    mutable words: [u32; 3] = [11u32, 23u32, 37u32];
    let bytes: @mutable [u8; 4] = @mutable words[1..2] as @mutable [u8; 4];
    bytes[0]
}"#;
    assert_eq!(verdict(source), "accepted");
    assert_eq!(verdict(&source.replace("1..2", "1..3")), "rejected");
    assert_eq!(
        verdict(&source.replace("bytes[0]", "words[1] = 0u32; bytes[0]")),
        "rejected"
    );
    assert_eq!(
        verdict(&source.replace("mutable words:", "let words:")),
        "rejected"
    );
}

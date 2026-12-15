//! One byte of a borrowed byte view, `view[index]`. Read from source, as a
//! Build program: a Build that is handed a path looks at its first byte.
//!
//! byte_views.md, `ByteSequenceRead`: "`u64` index and length; dominating
//! length observation of the identical view; checked `index < length`". The
//! lowered form measures the view and reads the byte directly after, and the
//! read owes `index < length` against that measurement. So a read is accepted
//! exactly where the program has shown the index lies inside this view: a
//! `requires` clause, or a guard, over this view's own `length`.

use crate::tests::byte_domains::judge_build;
use crate::tests::*;
use terminal_psi::OperationKind;

#[test]
fn a_representation_view_count_must_measure_its_captured_descriptor() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        r#"
machine build_entry(words: @[u32], peer: @[u32]) requires words.length <= 2 {
    let earlier: u64 = peer.length;
    let bytes: @[u8] = words as @[u8];
    consume(bytes);
}
machine consume(bytes: @[u8]) {}
"#,
    );
    let mut elaboration = crate::lowering::elaborate_for(
        &typed,
        roster(
            &[symbol(&typed, "build_entry")],
            &[Some(package())],
            source_provenance::DependencyScope::Build,
        ),
        terminal_codec::TerminalPublication::Invocation,
    )
    .unwrap();
    let machine = elaboration
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine
                .blocks
                .iter()
                .flat_map(|block| &block.operations)
                .any(|operation| {
                    matches!(
                        operation.kind,
                        OperationKind::EstablishElementView {
                            region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                            ..
                        }
                    )
                })
        })
        .unwrap();
    let earlier = machine
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .find(|operation| matches!(operation.kind, OperationKind::ElementViewLength { .. }))
        .unwrap()
        .result
        .expect_scalar()
        .id;
    let operation = machine
        .blocks
        .iter_mut()
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            matches!(
                operation.kind,
                OperationKind::EstablishElementView {
                    region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                    ..
                }
            )
        })
        .unwrap();
    let OperationKind::EstablishElementView {
        region: terminal_psi::ElementViewRegion::WholeRepresentation { source_length, .. },
        ..
    } = &mut operation.kind
    else {
        unreachable!()
    };
    assert_ne!(*source_length, earlier);
    *source_length = earlier;
    let refusal = match judge(Ok(elaboration)) {
        Err(refusal) | Ok(RouteVerdict::FallBack(refusal)) => refusal,
        other => panic!("a substituted measurement must refuse: {other:?}"),
    };
    assert!(
        refusal
            .detail
            .contains("source length is not its view's measurement directly before it"),
        "{refusal:?}"
    );
}

/// `accepted`, `rejected` with what the program could not establish, or the
/// refusal's text.
fn verdict(build: &str) -> String {
    match judge_build(build) {
        Err(crate::CompilationRefusal::Elaboration(refusal))
        | Ok(RouteVerdict::FallBack(refusal)) => refusal.detail,
        Ok(RouteVerdict::Accepted(accepted)) => {
            accepted.publish_invocation().unwrap();
            "accepted".to_owned()
        }
        Ok(RouteVerdict::Rejected {
            unestablished,
            violations,
            ..
        }) => match (&unestablished[..], &violations[..]) {
            ([first, ..], _) => format!("rejected: {}", first.detail),
            ([], [first, ..]) => format!("rejected: {}", first.statement),
            ([], []) => "rejected".to_owned(),
        },
        other => panic!("{other:?}"),
    }
}

#[test]
fn image_dimensions_establish_the_representation_view_count() {
    let result = judge_build(
        r#"
machine build_entry(width: u32, height: u32, pixels: @[i32])
requires width > 0 && width <= 8192
requires height > 0 && height <= 8192
requires pixels.length == (width as u64) * (height as u64)
{
    let bytes: @[u8] = pixels as @[u8];
    consume(bytes);
}
machine consume(bytes: @[u8]) {}
"#,
    )
    .unwrap();
    assert!(matches!(result, RouteVerdict::Accepted(_)), "{result:#?}");
}

#[test]
fn representation_views_do_not_gain_writable_access_or_boolean_validity() {
    let mutable = judge_build(
        r#"
machine build_entry(words: @[u32]) requires words.length <= 2 {
    let bytes: @[u8] = words as @[u8];
    mutate(bytes);
}
machine mutate(bytes: @mutable [u8]) {}
"#,
    );
    match mutable {
        Ok(RouteVerdict::Rejected { violations, .. }) => assert!(
            violations.iter().any(|violation| violation
                .statement
                .contains("caller lends only immutable access")),
            "{violations:?}"
        ),
        other => panic!("shared representation bytes cannot grant writable access: {other:?}"),
    }
    let boolean = verdict(
        r#"
machine build_entry(values: @[bool]) requires values.length <= 2 {
    let bytes: @[u8] = values as @[u8];
    consume(bytes);
}
machine consume(bytes: @[u8]) {}
"#,
    );
    assert!(
        boolean.contains("target elements do not exactly tile its source elements"),
        "{boolean}"
    );
}

#[test]
fn a_byte_is_read_where_the_view_is_known_to_reach_it() {
    // The caller owes the bound.
    assert_eq!(
        verdict(
            "machine first(path: @[u8]) -> u8 requires path.length > 0 { path[0] }
machine build_entry(path: @[u8]) { transition path.length > 0 { true -> use(first(path)), false -> none() } }
machine use(byte: u8) { }
machine none() { }"
        ),
        "accepted"
    );
    // A guard over the view's own length, with the read in the arm it
    // selects.
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8]) { transition path.length > 0 { true -> use(path[0]), false -> none() } }
machine use(byte: u8) { }
machine none() { }"
        ),
        "accepted"
    );
    // An index chosen at run time, and two reads of one view.
    assert_eq!(
        verdict(
            "machine at(path: @[u8], index: u64) -> u8 requires index < path.length { path[index] }
machine both(path: @[u8]) -> u8 requires path.length > 1 { path[0] ^ path[1] }
machine build_entry(path: @[u8]) { transition path.length > 1 { true -> use(at(path, 1), both(path)), false -> none() } }
machine use(one: u8, two: u8) { }
machine none() { }"
        ),
        "accepted"
    );
    // The same view under another name.
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8]) requires path.length > 0 { let view: @[u8] = path; use(view[0]); }
machine use(byte: u8) { }"
        ),
        "accepted"
    );
}

#[test]
fn a_byte_past_what_the_view_is_known_to_hold_is_rejected() {
    // Nothing says the view holds a byte.
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8]) { use(path[0]); }
machine use(byte: u8) { }"
        ),
        "rejected"
    );
    // The bound is one short.
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8]) requires path.length > 0 { use(path[1]); }
machine use(byte: u8) { }"
        ),
        "rejected"
    );
    // The bound is on another view: "An arbitrary equal-valued length,
    // other view ... supplies no length custody."
    assert_eq!(
        verdict(
            "machine build_entry(known: @[u8], path: @[u8]) requires known.length > 0 { use(path[0]); }
machine use(byte: u8) { }"
        ),
        "rejected"
    );
}

#[test]
fn a_typed_slice_read_needs_a_bound_on_its_own_descriptor() {
    let source = |view: &str, index: u64| {
        format!(
            "machine build_entry(numbers: @[u32], peer: @[u32]) requires {view}.length > 0 {{ use(numbers[{index}]); }}
             machine use(number: u32) {{ }}"
        )
    };
    assert_eq!(verdict(&source("numbers", 0)), "accepted");
    assert_eq!(verdict(&source("numbers", 1)), "rejected");
    assert_eq!(verdict(&source("peer", 0)), "rejected");
}

/// A window of a shared typed slice, as in the tail recursion `s[1..]`, keeps
/// the slice's backing and checks its endpoints against that view's own
/// length. A mutable typed slice is not given a window by this read path.
#[test]
fn a_typed_slice_window_needs_bounds_on_its_own_descriptor() {
    let source = |view: &str, window: &str| {
        format!(
            "machine build_entry(numbers: @[u32], peer: @[u32]) requires {view}.length > 1 {{
                 let rest: @[u32] = numbers[{window}]; use(rest[0]);
             }}
             machine use(number: u32) {{ }}"
        )
    };
    assert_eq!(verdict(&source("numbers", "1..")), "accepted");
    assert_eq!(verdict(&source("numbers", "1..2")), "accepted");
    assert!(verdict(&source("numbers", "1..3")).starts_with("rejected"));
    assert!(verdict(&source("peer", "1..")).starts_with("rejected"));
    let from_mutable = "machine build_entry(numbers: @mutable [u32]) requires numbers.length > 1 {
        let rest: @[u32] = numbers[1..];
    }";
    assert_eq!(verdict(from_mutable), "accepted");
    let unrequested_mutable = from_mutable.replace("rest: @[u32]", "rest: @mutable [u32]");
    assert_ne!(verdict(&unrequested_mutable), "accepted");
}

/// The lowered form of an accepted read is the measurement of the view and
/// then the read that names it, with nothing between.
#[test]
fn a_byte_read_names_the_measurement_made_directly_before_it() {
    let accepted = match judge_build(
        "machine build_entry(path: @[u8]) requires path.length > 0 { use(path[0]); }
machine use(byte: u8) { }",
    )
    .unwrap()
    {
        RouteVerdict::Accepted(accepted) => *accepted,
        other => panic!("{other:?}"),
    };
    let found = accepted
        .elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| &machine.blocks)
        .flat_map(|block| block.operations.windows(2))
        .filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
            (
                OperationKind::ByteSequenceLength { source: measured },
                OperationKind::ByteSequenceRead { source, length, .. },
            ) => Some(
                measured.place == source.place
                    && measured.path.is_empty()
                    && source.path.is_empty()
                    && pair[0].result.scalar_ref().map(|result| result.id) == Some(*length),
            ),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(found, [true]);
}

/// Plain fixed-width integer byte indices convert to `u64`: narrower unsigned
/// widths widen losslessly, signed selectors must prove `0 <= index`, and
/// every selector still owes `index < path.length` while non-integers refuse.
#[test]
fn fixed_width_byte_view_indices_require_nonnegativity_and_bounds() {
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], index: u8) requires path.length > 255 { use(path[index]); }
machine use(byte: u8) { }"
        ),
        "accepted"
    );
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], index: u8) requires path.length > 100 { use(path[index]); }
machine use(byte: u8) { }"
        ),
        "rejected"
    );
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], index: i32) requires 0 <= index && index < path.length { use(path[index]); }
machine use(byte: u8) { }"
        ),
        "accepted"
    );
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], index: i32) requires index < path.length { use(path[index]); }
machine use(byte: u8) { }"
        ),
        "rejected"
    );
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], index: bool) requires path.length > 2 { use(path[index]); }
machine use(byte: u8) { }"
        ),
        "rejected: byte view index that is not a plain fixed integer while reading the body of `build_entry`"
    );
}

/// A record keeps the descriptor's own extent and backing. A sibling view's
/// bound cannot authorize its bytes, even under the same enclosing record.
#[test]
fn stored_byte_reads_keep_their_field_extent_and_bounds() {
    // A literal's exact extent survives storing its descriptor. The sibling
    // literal has another extent and cannot justify reading past this field.
    let literal = r#"
data Holder<'held> { known: @'held [u8]; path: @'held [u8]; }
machine build_entry() {
    let holder: Holder = Holder { known: "AB", path: "%" };
    use(holder.path[0]);
}
machine use(byte: u8) {}
"#;
    assert_eq!(verdict(literal), "accepted");
    assert_eq!(verdict(&literal.replace("path[0]", "path[1]")), "rejected");
    assert_eq!(
        verdict(&literal.replace("path: \"%\"", "path: \"\"")),
        "rejected"
    );

    let source = r#"
data Holder<'held> { known: @'held [u8]; path: @'held [u8]; }
data Outer<'held> { holder: Holder<'held>; count: u32; }
machine build_entry<'held>(outer: @Outer<'held>)
requires outer.holder.path.length > 0
{ use(outer.holder.path[0]); }
machine use(byte: u8) {}
"#;
    assert_eq!(verdict(source), "accepted");
    for changed in [
        source.replace("requires outer.holder.path.length > 0", ""),
        source.replace(
            "requires outer.holder.path.length > 0",
            "requires outer.holder.known.length > 0",
        ),
        source.replace("path[0]", "path[1]"),
    ] {
        assert_eq!(verdict(&changed), "rejected", "{changed}");
    }
    let accepted = match judge_build(source).unwrap() {
        RouteVerdict::Accepted(accepted) => *accepted,
        other => panic!("{other:?}"),
    };
    let pairs = accepted
        .elaboration
        .module
        .machines
        .iter()
        .flat_map(|machine| &machine.blocks)
        .flat_map(|block| block.operations.windows(2))
        .filter_map(|pair| match (&pair[0].kind, &pair[1].kind) {
            (
                OperationKind::StructuralByteSequenceFieldLength {
                    source: measured,
                    path: measured_path,
                    field: measured_field,
                },
                OperationKind::StructuralByteSequenceFieldRead {
                    source,
                    path,
                    field,
                    length,
                    ..
                },
            ) => Some(
                measured == source
                    && measured_path == path
                    && measured_field == field
                    && !path.is_empty()
                    && pair[0]
                        .result
                        .scalar_ref()
                        .is_some_and(|result| result.id == *length),
            ),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(pairs, [true]);
    accepted.publish_invocation().unwrap();
}

/// Receiving an edited program must rejoin its exact field and length;
/// a valid bound on the original field cannot authenticate a sibling read.
#[test]
fn a_stored_byte_read_cannot_substitute_a_sibling_field() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        r#"
data Holder<'held> { left: @'held [u8]; right: @'held [u8]; }
machine build_entry<'held>(holder: @Holder<'held>)
requires holder.left.length > 0 && holder.right.length > 0
{ use(holder.left[0], holder.right[0]); }
machine use(left: u8, right: u8) {}
"#,
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    assert!(matches!(
        judge(Ok(elaborate())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let mut changed = elaborate();
    let fields = changed
        .module
        .machines
        .iter()
        .flat_map(|machine| machine.operations())
        .filter_map(|operation| match operation.kind {
            OperationKind::StructuralByteSequenceFieldRead { field, .. } => Some(field),
            _ => None,
        })
        .collect::<Vec<_>>();
    assert_eq!(fields.len(), 2);
    assert_ne!(fields[0], fields[1]);
    let read = changed
        .module
        .machines
        .iter_mut()
        .flat_map(|machine| &mut machine.blocks)
        .flat_map(|block| &mut block.operations)
        .find(|operation| {
            matches!(
                operation.kind,
                OperationKind::StructuralByteSequenceFieldRead { .. }
            )
        })
        .unwrap();
    let OperationKind::StructuralByteSequenceFieldRead { field, .. } = &mut read.kind else {
        unreachable!()
    };
    *field = fields[1];
    assert!(!matches!(judge(Ok(changed)), Ok(RouteVerdict::Accepted(_))));
}

#[test]
fn a_shared_subslice_keeps_the_lifetime_of_the_view_expression() {
    let program = r#"
        machine window(words: @[u32]) -> @[u16] requires words.length == 2u64 {
            (words as @[u16])[1u64..4u64]
        }
        machine build_entry(words: @[u32]) requires words.length == 2u64 {
            let result: @[u16] = window(words);
            match result.length == 3u64 {
                true -> consume(result[2u64]),
                false -> {}
            }
        }
        machine consume(value: u16) {}
    "#;
    let alias = program.replace(
        "(words as @[u16])[",
        "let halves: @[u16] = words as @[u16]; @halves[",
    );
    for source in [program, &alias] {
        assert_eq!(verdict(source), "accepted", "{source}");
        for range in ["2u64..5u64", "3u64..1u64"] {
            let refusal = verdict(&source.replace("1u64..4u64", range));
            assert!(refusal.starts_with("rejected"), "{range}: {refusal}");
        }
    }
    let upgrade = alias.replace("@halves[", "@mutable halves[");
    let refusal = verdict(&upgrade);
    assert!(
        refusal.contains("typed array view whose written access differs from its destination"),
        "{refusal}"
    );

    // A descriptor of a local array still cannot leave the machine.
    let local = alias.replace(
        "let halves: @[u16] = words as @[u16];",
        "let local_array: [u16; 4] = [1u16, 2u16, 3u16, 4u16]; let halves: @[u16] = @local_array[..];",
    );
    let refusal = verdict(&local);
    assert!(refusal.contains("does not outlive"), "{refusal}");
}

#[test]
fn returned_representation_views_keep_their_backing_for_subslicing() {
    for program in [
        r#"
        machine halves(words: @[u32]) -> @[u16] requires words.length == 2u64 {
            words as @[u16]
        }
        machine build_entry(words: @[u32]) requires words.length == 2u64 {
            let converted: @[u16] = halves(words);
            match converted.length == 4u64 {
                true -> {
                    let tail: @[u16] = @converted[2u64..4u64];
                    consume(tail[1u64]);
                },
                false -> {}
            }
        }
        machine consume(value: u16) {}
        "#,
        r#"
        machine octets(words: @[u32]) -> @[u8] requires words.length == 1u64 {
            let halves: @[u16] = words as @[u16];
            halves as @[u8]
        }
        machine build_entry() {
            let words: [u32; 2] = [1u32, 2u32];
            let converted: @[u8] = octets(@words[1u64..2u64]);
            match converted.length == 4u64 {
                true -> {
                    let tail: @[u8] = @converted[2u64..4u64];
                    consume(tail[0u64]);
                },
                false -> {}
            }
        }
        machine consume(value: u8) {}
        "#,
    ] {
        assert_eq!(verdict(program), "accepted", "{program}");
        // The helper establishes the backing. The caller still owes the
        // bounds against the returned descriptor's own length.
        for range in ["2u64..5u64", "3u64..1u64"] {
            let refusal = verdict(&program.replace("2u64..4u64", range));
            assert!(
                refusal.starts_with("rejected")
                    && !refusal.contains("without authenticated backing"),
                "{range}: {refusal}"
            );
        }
    }
}

#[test]
fn shared_subslices_keep_the_backing_across_representation_changes() {
    for program in [
        r#"
        data Pair [copy] { low: u16; high: u16; }
        machine build_entry(words: @[u32]) requires words.length == 2u64 {
            let pairs: @[Pair] = words as @[Pair];
            let tail: @[Pair] = @pairs[1u64..2u64];
            consume(tail[0u64].high);
        }
        machine consume(value: u16) {}
        "#,
        r#"
        machine build_entry(words: @[u32]) requires words.length == 2u64 {
            let halves: @[u16] = words as @[u16];
            let bytes: @[u8] = halves as @[u8];
            let alias: @[u8] = bytes;
            let tail: @[u8] = @alias[4u64..8u64];
            let end: @[u8] = @tail[3u64..4u64];
            consume(end[0u64]);
        }
        machine consume(value: u8) {}
        "#,
        r#"
        machine build_entry() {
            let words: [u32; 2] = [1u32, 2u32];
            let selected: @[u32] = @words[1u64..2u64];
            let halves: @[u16] = selected as @[u16];
            let tail: @[u16] = @halves[1u64..2u64];
            consume(tail[0u64]);
        }
        machine consume(value: u16) {}
        "#,
    ] {
        assert_eq!(verdict(program), "accepted", "{program}");
    }
}

#[test]
fn a_subslice_keeps_the_selected_bytes_and_exact_extent() {
    let program = r#"
        machine next(path: @[u8]) -> u8 requires path.length > 1 {
            let suffix: @[u8] = path[1..];
            suffix[0]
        }
        machine build_entry(path: @[u8]) {
            transition path.length > 1 { true -> use(next(path)), false -> none() }
        }
        machine use(value: u8) {}
        machine none() {}
    "#;
    assert_eq!(verdict(program), "accepted");
}

#[test]
fn a_subslice_of_a_returned_window_keeps_the_indexed_inline_field() {
    let source = r#"
        data Row { bytes: [u8; 4]; length: u64; }
        data Table { rows: [Row; 2]; }
        machine prefix(row: @Row) -> @[u8] {
            transition row.length <= 4 {
                true -> @row.bytes[0..row.length],
                false -> @row.bytes[0..0]
            }
        }
        machine consume(bytes: @[u8]) {}
        machine build_entry(table: @Table, index: u64) requires index < 2 {
            let bytes: @[u8] = prefix(@table.rows[index]);
            match bytes.length > 1 {
                true -> consume(@bytes[1..bytes.length]),
                false -> {}
            };
        }
    "#;
    assert_eq!(
        verdict(&source.replace("rows[index]", "rows[1]")),
        "accepted"
    );
    assert_eq!(verdict(source), "accepted");
    assert_eq!(verdict(&source.replace("u8", "u16")), "accepted");

    // Moving the selector into a helper erases its coordinate at
    // the call boundary, but the inline field still backs the window.
    let returned = source
        .replace("prefix(@table.rows[index])", "selected(table, index)")
        .replace(
            "machine consume",
            "machine selected(table: @Table, index: u64) -> @[u8] requires index < 2 {
                prefix(@table.rows[index])
            }
            machine consume",
        );
    assert_eq!(verdict(&returned), "accepted");
    assert_eq!(verdict(&returned.replace("u8", "u16")), "accepted");

    // The row has four bytes, but its returned prefix can be shorter.
    for program in [source, returned.as_str()] {
        let past_end = program.replace("1..bytes.length", "1..4");
        let refusal = verdict(&past_end);
        assert!(
            refusal.starts_with("rejected") && !refusal.contains("without authenticated backing"),
            "{refusal}"
        );

        // Request mutable access without changing the consumer. This
        // isolates the permission on the subslice itself.
        let upgrade = program.replace("consume(@bytes", "consume(@mutable bytes");
        let refusal = verdict(&upgrade);
        assert!(
            refusal.contains("a subslice without authenticated backing and access"),
            "{refusal}"
        );

        // An actual write through a local also requires that permission.
        let write = program.replace(
            "consume(@bytes[1..bytes.length])",
            "{
                let denied: @mutable [u8] = @mutable bytes[1..bytes.length];
                match denied.length > 0 {
                    true -> { denied[0] = 7; },
                    false -> {}
                };
            }",
        );
        let refusal = verdict(&write);
        assert!(
            refusal.contains("a subslice without authenticated backing and access"),
            "{refusal}"
        );

        // With a mutable callee, checking the call can first require
        // the exact storage address that the returning helper erased.
        let call = upgrade.replace("consume(bytes: @[u8])", "consume(bytes: @mutable [u8])");
        let refusal = verdict(&call);
        assert!(
            refusal.contains("a subslice without authenticated backing and access")
                || (program == returned
                    && refusal.contains("captured storage address has an erased element selector")),
            "{refusal}"
        );
    }
}

#[test]
fn mutable_windows_reborrow_the_same_backing_without_moving_the_parent() {
    let source = r#"
        machine write(bytes: @mutable [u8]) requires bytes.length > 0 { bytes[0] = 7; }
        machine window(bytes: @mutable [u8], end: u64)
            requires end > 0 && end <= bytes.length
        { write(@mutable bytes[0..end]); }
        machine build_entry() {
            mutable bytes: [u8; 3] = [17, 42, 99];
            window(@mutable bytes[..], 2);
            use_byte(bytes[0]);
        }
        machine use_byte(byte: u8) {}
    "#;
    assert_eq!(verdict(source), "accepted");
    let shared = source.replace("window(bytes: @mutable [u8]", "window(bytes: @[u8]");
    let refusal = verdict(&shared);
    assert!(
        refusal.contains("a subslice without authenticated backing and access"),
        "{refusal}"
    );
    let unbounded = source.replace("end > 0 && end <= bytes.length", "end > 0");
    assert!(verdict(&unbounded).starts_with("rejected"));

    let direct = source.replace(
        "window(@mutable bytes[..], 2);",
        "write(@mutable bytes[1..2]);",
    );
    assert_eq!(verdict(&direct), "accepted");

    let shared = r#"
        machine read(bytes: @[u8]) -> u8 requires bytes.length > 0 { bytes[0] }
        machine window(bytes: @[u8]) -> u8 requires bytes.length > 0 {
            read(@bytes[0..1])
        }
        machine build_entry(bytes: @[u8]) requires bytes.length > 0 { use_byte(window(bytes)); }
        machine use_byte(byte: u8) {}
    "#;
    assert_eq!(verdict(shared), "accepted");

    let cohort = r#"
        machine build_entry(bytes: @mutable [u8]) requires bytes.length > 0 {
            let selected: @[u8] = @bytes[0..1];
            use_byte(selected[0]);
            bytes[0] = 9;
        }
        machine use_byte(byte: u8) {}
    "#;
    assert_eq!(verdict(cohort), "accepted");
    let conflict = cohort.replace(
        "use_byte(selected[0]);\n            bytes[0] = 9;",
        "bytes[0] = 9;\n            use_byte(selected[0]);",
    );
    let rejected = judge_build(&conflict);
    let Ok(RouteVerdict::Rejected { conflicts, .. }) = rejected else {
        panic!("the parent write must conflict with its live shared child: {rejected:?}");
    };
    assert!(
        conflicts
            .iter()
            .any(|conflict| conflict.conflict == crate::LoanConflict::ChangeWhileBorrowed),
        "{conflicts:?}"
    );
}

#[test]
fn a_length_can_be_used_directly_as_a_call_argument() {
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8]) { use(path.length); } machine use(length: u64) {}"
        ),
        "accepted"
    );
}

#[test]
fn shared_subslices_compose_with_literals_calls_and_stored_views() {
    for program in [
        r#"machine first(path: @[u8]) -> u8 requires path.length > 0 { path[0] }
            machine build_entry() { use(first("AXYZ"[1..3])); }
            machine use(byte: u8) {}"#,
        r#"machine build_entry() { let bytes: @[u8] = "AXYZ"; let selected: @[u8] = bytes[1..3]; use(selected[1]); }
            machine use(byte: u8) {}"#,
        r#"machine build_entry(path: @[u8]) requires path.length > 2 {
                let selected: @[u8] = path[1..=2]; let suffix: @[u8] = selected[1..]; use(suffix[0]);
            } machine use(byte: u8) {}"#,
        r#"machine select<'a>(path: @'a [u8]) -> @'a [u8] requires path.length > 1 { path[1..] }
            machine build_entry(path: @[u8]) requires path.length > 1 { let selected: @[u8] = select(path); use(selected.length); }
            machine use(length: u64) {}"#,
        r#"data Holder<'a> { bytes: @'a [u8]; }
            machine build_entry<'a>(holder: @Holder<'a>) requires holder.bytes.length > 1 {
                let selected: @[u8] = holder.bytes[1..]; use(selected[0]);
            } machine use(byte: u8) {}"#,
        r#"machine first(path: @[u8]) -> u8 requires path.length > 0 { path[0] }
            machine build_entry() { let path: @[u8] = "AXYZ"; use(first(path[1..3])); }
            machine use(byte: u8) {}"#,
        r#"machine build_entry(path: @[u8]) { let empty: @[u8] = path[path.length..]; use(empty.length); }
            machine use(length: u64) {}"#,
    ] {
        assert_eq!(verdict(program), "accepted", "{program}");
    }
}

const QUALIFIED_BYTE_RANGE: &str = r#"
        domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);
        machine prefix_length(path: @[u8] in Path, position: u64) -> u64
        requires position <= path.length {
            let prefix: @[u8] = @path[0..position];
            prefix.length
        }
        machine build_entry() {
            let length: u64 = prefix_length("foo/bar" as +Path, 3);
        }
    "#;

#[test]
fn an_undeclared_qualified_byte_range_is_refused() {
    let actual = verdict(QUALIFIED_BYTE_RANGE);
    assert!(
        actual.starts_with("rejected:")
            && actual.contains("no `[..]` declaration accepts collection `@[u8][in Path]`"),
        "{actual}"
    );
}

#[test]
fn an_explicit_domain_cast_permits_the_builtin_byte_range_and_keeps_its_bounds() {
    let program =
        QUALIFIED_BYTE_RANGE.replace("@path[0..position]", "@(path as -Path)[0..position]");
    match judge_build(&program).unwrap() {
        RouteVerdict::Accepted(accepted) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("the explicitly unqualified byte range must be accepted: {other:?}"),
    }

    let outside = program.replace(r#""foo/bar" as +Path, 3"#, r#""foo/bar" as +Path, 8"#);
    assert_eq!(verdict(&outside), "rejected");
}

const QUALIFIED_PREFIX_CAST: &str = r#"
    domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);
    machine prefix_length(path: @[u8] in Path, position: u64) -> u64
    requires position <= path.length {
        let selected: @[u8] in Path = path[0..position] as +Path;
        selected.length
    }
    machine build_entry() {
        let length: u64 = prefix_length("foo/bar" as +Path, 3);
    }
"#;

#[test]
fn prefix_domain_cast_cannot_supply_a_missing_qualified_range_type() {
    let actual = verdict(QUALIFIED_PREFIX_CAST);
    assert!(
        actual.contains("domain cast whose operand's declared type typing does not read yet"),
        "an outer qualification cannot select a range of qualified operands: {actual}"
    );
}

#[test]
fn prefix_domain_cast_reestablishes_the_predicate_after_explicit_removal() {
    let source = QUALIFIED_PREFIX_CAST.replace(
        "path[0..position] as +Path",
        "(path as -Path)[0..position] as +Path",
    );
    let typed = crate::prepare_fixture(crate::tests::build_purpose::frontier_with_core(
        "machine product_entry() {}",
        &format!("use {{omega}}/language/core/collections/byte_observation.omg;\n{source}"),
        source_provenance::DependencyScope::Build,
        &[(
            "collections/byte_observation.omg",
            "byte_observation",
            include_str!(concat!(
                env!("CARGO_MANIFEST_DIR"),
                "/../../../../../../../source/library/core/collections/byte_observation.omg"
            )),
        )],
    ));
    let prefix_symbol = crate::tests::build_purpose::symbol(typed.trees(), "prefix_length");
    let entry = crate::tests::build_purpose::symbol(typed.trees(), "build_entry");
    let verdicts = crate::judge_compilation(
        crate::lowering::prepare_compilation(
            &typed,
            crate::tests::build_purpose::roster(
                &[entry],
                &[Some(crate::tests::build_purpose::package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .expect("fixture must lower to Psi")
        .program,
    );
    match crate::tests::entryless::whole_subject_result(verdicts).unwrap() {
        RouteVerdict::Accepted(accepted) => {
            let prefix = accepted
                .elaboration
                .machines
                .iter()
                .find_map(|(id, symbol)| (*symbol == prefix_symbol).then_some(id))
                .unwrap();
            let machine = accepted
                .elaboration
                .module
                .machines
                .iter()
                .find(|machine| machine.id == prefix)
                .unwrap();
            let mut ranges = 0;
            for operation in machine.blocks.iter().flat_map(|block| &block.operations) {
                if matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. }) {
                    let result = operation.result.as_structural().unwrap();
                    assert!(result.qualifications.is_empty());
                    assert!(result.projected_qualifications.is_empty());
                    assert!(result.qualification_establishments.is_empty());
                    ranges += 1;
                }
            }
            assert_eq!(ranges, 1, "prefix_length keeps its own raw range producer");
            terminal_semantics::structural_qualifications::validate(&accepted.elaboration.module)
                .expect("standalone artifact ingress must reconstruct the same prefix evidence");
            accepted.publish_invocation().unwrap();
        }
        other => panic!("the prefix must prove Path on its raw borrowed bytes: {other:?}"),
    }
    let outside = source.replace(r#""foo/bar" as +Path, 3"#, r#""foo/bar" as +Path, 8"#);
    match judge_build(&outside).unwrap() {
        RouteVerdict::Rejected {
            violations,
            unproved,
            ..
        } => {
            let reasons = violations
                .iter()
                .map(|row| row.message())
                .chain(unproved.iter().map(|row| row.statement.clone()))
                .collect::<Vec<_>>();
            eprintln!("outside-prefix rejection: {reasons:?}");
            assert!(
                reasons.iter().any(|reason| {
                    reason.contains("cannot prove requires clause 1")
                        || reason.contains("cannot prove requires contract for call prefix_length")
                }),
                "the caller must still prove position <= path.length: {reasons:?}"
            );
        }
        other => panic!("an eight-byte prefix of seven bytes must fail its bound: {other:?}"),
    }
}

#[test]
fn adding_a_domain_back_does_not_acquire_a_builtin_byte_range() {
    let program = QUALIFIED_BYTE_RANGE.replace(
        "@path[0..position]",
        "@((path as -Path) as +Path)[0..position]",
    );
    let actual = verdict(&program);
    assert!(
        actual.starts_with("rejected:")
            && actual.contains("no `[..]` declaration accepts collection `@[u8][in [u8]::Path]`"),
        "{actual}"
    );
}

#[test]
fn a_declared_qualified_byte_range_is_not_taken_as_builtin() {
    let program = QUALIFIED_BYTE_RANGE;
    let authored = format!(
        r#"machine [..] alternative(path: @[u8] in Path, start: u64, end: u64) -> @[u8] {{
               "alternative"
           }}
           {program}"#
    );
    // The declared operator already returns a view. An extra borrow of
    // that result cannot initialize a single-layer byte view.
    let actual = judge_build(&authored).unwrap();
    let RouteVerdict::Rejected { violations, .. } = actual else {
        panic!("expected a source violation: {actual:?}");
    };
    let [violation] = violations.as_slice() else {
        panic!("expected one violation: {violations:?}");
    };
    assert_eq!(
        violation.statement,
        "borrow without a reference destination while reading the local binding of \
         `prefix_length::entry::prefix` while reading the body of `prefix_length`"
    );

    let direct = authored.replace("@path[0..position]", "path[0..position]");
    let result = judge_build(&direct).unwrap();
    let RouteVerdict::Accepted(accepted) = result else {
        panic!("the declared range returns the requested byte view: {result:?}");
    };
    let elaboration = &accepted.elaboration;
    let prefix = elaboration
        .module
        .machines
        .iter()
        .find(|machine| elaboration.names.get(machine.id).unwrap().machine == "prefix_length")
        .unwrap();
    let callees: Vec<_> = prefix
        .blocks
        .iter()
        .flat_map(|block| &block.operations)
        .filter_map(|operation| operation.kind.direct_callee())
        .map(|callee| elaboration.names.get(callee).unwrap().machine.as_str())
        .collect();
    assert_eq!(callees, ["alternative"]);
    accepted.publish_invocation().unwrap();
}

#[test]
fn subslice_bounds_must_belong_to_the_same_view_and_be_ordered() {
    for program in [
        "machine build_entry(path: @[u8]) requires path.length > 2 { let selected: @[u8] = path[2..1]; }",
        "machine build_entry(path: @[u8]) requires path.length > 0 { let selected: @[u8] = path[0..2]; }",
        "machine build_entry(other: @[u8], path: @[u8]) requires other.length > 2 { let selected: @[u8] = path[1..2]; }",
        "machine build_entry(path: @[u8]) requires path.length > 1 { let selected: @[u8] = path[1..1]; use(selected[0]); } machine use(byte: u8) {}",
    ] {
        assert_eq!(verdict(program), "rejected", "{program}");
    }
}

#[test]
fn a_subslice_cannot_claim_another_measurement_or_mutable_access() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        r#"
        machine build_entry(path: @[u8]) requires path.length > 1 {
            let selected: @[u8] = path[1..]; use(selected[0]);
        } machine use(byte: u8) {}
    "#,
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    assert!(matches!(
        judge(Ok(elaborate())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    for fault in 0..5 {
        let mut changed = elaborate();
        let machine = changed
            .module
            .machines
            .iter_mut()
            .find(|machine| {
                machine
                    .blocks
                    .iter()
                    .flat_map(|block| &block.operations)
                    .any(|operation| {
                        matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. })
                    })
            })
            .unwrap();
        let slice = machine
            .blocks
            .iter_mut()
            .flat_map(|block| &mut block.operations)
            .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceSubslice { .. }))
            .unwrap();
        let OperationKind::ByteSequenceSubslice {
            source,
            start,
            length,
            ..
        } = &mut slice.kind
        else {
            unreachable!()
        };
        match fault {
            0 => *length = *start,
            1 => source.access = terminal_psi::StructuralAccess::MutableBorrow,
            2 => {
                let terminal_psi::OperationResult::Structural(result) = &mut slice.result else {
                    unreachable!()
                };
                result.multiplicity = terminal_psi::StructuralMultiplicity::Affine;
            }
            3 => {
                machine.structural_parameters[0].access =
                    terminal_psi::StructuralAccess::WriteOnlyBorrow;
            }
            4 => {
                let input = &mut machine.structural_parameters[0];
                input.multiplicity = terminal_psi::StructuralMultiplicity::Affine;
                let declaration = changed
                    .module
                    .types
                    .structural_types
                    .iter_mut()
                    .find(|row| row.id == input.structural_type)
                    .unwrap();
                declaration.shape = terminal_psi::StructuralTypeShape::ByteSequence(
                    terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
                );
            }
            _ => unreachable!(),
        }
        assert!(
            !matches!(judge(Ok(changed)), Ok(RouteVerdict::Accepted(_))),
            "fault {fault} accepted"
        );
    }
}

#[test]
fn fixed_byte_arrays_can_supply_borrowed_view_parameters() {
    for access in ["@", "@mutable"] {
        let program = format!(
            r#"
            machine count(bytes: {access} [u8]) -> u64 {{ bytes.length }}
            machine middle(bytes: {access} [u8]) -> u8 {{
                transition bytes.length > 1 {{ true -> bytes[1], false -> 0 }}
            }}
            machine build_entry() {{
                mutable bytes: [u8; 3] = [17, 42, 99];
                use(count({access} bytes[..]), middle({access} bytes[..]));
                use_byte(bytes[0]);
            }}
            machine use(extent: u64, middle: u8) {{}}
            machine use_byte(byte: u8) {{}}
        "#
        );
        assert_eq!(verdict(&program), "accepted", "{program}");
    }
}

#[test]
fn an_exclusive_array_view_lends_shared_access_after_its_cohort_ends() {
    let source = |uses: &str| {
        format!(
            r#"
            machine demand(bytes: @[u8]) requires bytes.length == 3 {{}}
            machine use_byte(byte: u8) {{}}
            machine build_entry() {{
                mutable bytes: [u8; 3] = [17, 42, 99];
                let view: @[u8] = @bytes[..];
                {uses}
                use_byte(bytes[0]);
            }}
        "#
        )
    };
    for uses in [
        "demand(view); demand(@mutable bytes[..]);",
        "demand(@bytes[..]); demand(view);",
        "demand(view); let writable: @mutable [u8] = @mutable bytes[..]; demand(writable);",
    ] {
        assert_eq!(verdict(&source(uses)), "accepted", "{uses}");
    }
    let rejected = judge_build(&source("demand(@mutable bytes[..]); demand(view);")).unwrap();
    assert!(
        matches!(rejected, RouteVerdict::Rejected { ref conflicts, .. }
            if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::ExclusiveAndShared)),
        "the written exclusive array formation overlaps the live shared view: {rejected:?}"
    );
    let immutable =
        source("demand(view); demand(@mutable bytes[..]);").replace("mutable bytes:", "let bytes:");
    assert_eq!(
        verdict(&immutable),
        "rejected: a mutable array view requires exclusive access to writable backing while reading \
         the body of `build_entry`"
    );
    let shared_source = judge_build(
        r#"
        machine demand(bytes: @mutable [u8]) requires bytes.length == 3 {}
        machine build_entry() {
            mutable bytes: [u8; 3] = [17, 42, 99];
            demand(@bytes[..]);
        }
    "#,
    )
    .unwrap();
    assert!(
        matches!(shared_source, RouteVerdict::Rejected { ref violations, .. }
            if violations.iter().any(|row| row.message().contains(
                "the explicit array view lends only immutable access"))),
        "a shared formation cannot grant exclusive access: {shared_source:?}"
    );
}

#[test]
fn explicit_array_views_keep_exact_length_and_release_the_original_backing() {
    for access in ["@", "@mutable"] {
        let program = format!(
            r#"
            machine demand(bytes: {access} [u8]) requires bytes.length == 3 {{}}
            machine build_entry() {{
                mutable bytes: [u8; 3] = [17, 42, 99];
                let view: {access} [u8] = {access} bytes[..];
                demand(view);
                use_byte(bytes[0]);
            }}
            machine use_byte(byte: u8) {{}}
        "#
        );
        assert_eq!(verdict(&program), "accepted", "{program}");
        let wrong_length = program.replace("bytes.length == 3", "bytes.length == 4");
        assert!(verdict(&wrong_length).starts_with("rejected"));
    }
}

/// `@entries[..]` of noncopy records forms the same whole-collection
/// element view a byte array does, so its length is the array's extent:
/// `require_four` holds for four entries and is refused for three.
#[test]
fn typed_whole_array_views_keep_exact_length_and_their_backing() {
    let program = r#"
        data Entry { value: i32; }
        machine require_four(length: u64) -> u64 requires length == 4 { length }
        machine extent(entries: @[Entry; 4]) -> u64 {
            let view: @[Entry] = @entries[..];
            require_four(view.length)
        }
        machine build_entry() {
            let entries: [Entry; 4] = [Entry { value: 7 }, Entry { value: 8 },
                Entry { value: 9 }, Entry { value: 10 }];
            use(extent(@entries));
            use(extent(@entries));
        }
        machine use(extent: u64) {}
    "#;
    assert_eq!(verdict(program), "accepted", "{program}");
    let short = program
        .replace("[Entry; 4]", "[Entry; 3]")
        .replace(", Entry { value: 10 }", "");
    assert!(
        verdict(&short).starts_with("rejected"),
        "a three-entry view cannot satisfy require_four: {short}"
    );
    let partial = program.replace("@entries[..]", "@entries[1..]");
    let refused = judge_build(&partial).unwrap();
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if !unproved.is_empty()
                && unproved.iter().all(|row| matches!(row.kind, ObligationKind::CallRequirement { .. }))),
        "the three-entry window cannot meet the four-entry contract: {refused:?}"
    );
    let partial_with_its_extent = partial
        .replace("require_four", "require_three")
        .replace("length == 4", "length == 3");
    assert_eq!(
        verdict(&partial_with_its_extent),
        "accepted",
        "{partial_with_its_extent}"
    );
}

#[test]
fn an_array_loan_keeps_its_element_type_and_requested_access() {
    assert_eq!(
        verdict(
            r#"machine count(bytes: @mutable @mutable [u8]) -> u64 { bytes.length }
            machine build_entry() {
                mutable bytes: [u8; 3] = [17, 42, 99]; use(count(@mutable bytes));
            }
            machine use(extent: u64) {}"#
        ),
        "typing argument types while reading the body of `build_entry`"
    );
    let zero_length = verdict(
        r#"
        machine count(bytes: @mutable [u8]) -> u64 { bytes.length }
        machine build_entry() {
            mutable bytes: [u8; 0] = [];
            use(count(@mutable bytes));
        }
        machine use(extent: u64) {}
    "#,
    );
    assert!(
        zero_length.starts_with("rejected:")
            && zero_length.contains("a reference to a fixed array is not a byte view"),
        "{zero_length}"
    );
    let unborrowed = verdict(
        r#"
        machine count(bytes: @[u8]) -> u64 { bytes.length }
        machine build_entry() {
            let bytes: [u8; 3] = [17, 42, 99];
            use(count(bytes));
        }
        machine use(extent: u64) {}
    "#,
    );
    assert!(unborrowed.starts_with("rejected"), "{unborrowed}");
    let shared_for_mutable = verdict(
        r#"
        machine count(bytes: @mutable [u8]) -> u64 { bytes.length }
        machine build_entry() {
            mutable bytes: [u8; 3] = [17, 42, 99];
            use(count(@bytes));
        }
        machine use(extent: u64) {}
    "#,
    );
    assert!(
        shared_for_mutable.starts_with("rejected"),
        "{shared_for_mutable}"
    );
    assert_eq!(
        verdict(
            r#"
        machine count(bytes: @mutable [u8]) -> u64 { bytes.length }
        machine build_entry() {
            mutable words: [u16; 3] = [17, 42, 99];
            use(count(@mutable words));
        }
        machine use(extent: u64) {}
    "#
        ),
        "typing argument types while reading the body of `build_entry`"
    );
}

#[test]
fn an_empty_byte_window_requires_existing_array_backing() {
    let mut accepted = match judge_build(
        "machine build_entry() { let bytes: [u8; 3] = [17, 42, 99]; use(@bytes[..]); } \
         machine use(bytes: @[u8]) {}",
    )
    .unwrap()
    {
        RouteVerdict::Accepted(accepted) => accepted,
        other => panic!("{other:?}"),
    };
    let types = &mut accepted.elaboration.module.types.structural_types;
    let array = types
        .iter()
        .find(|row| {
            matches!(
                row.shape,
                terminal_psi::StructuralTypeShape::FixedArray { .. }
            )
        })
        .unwrap()
        .id;
    let empty = [terminal_psi::StructuralPathSegment::FixedRange { start: 3, end: 3 }];
    assert_eq!(
        terminal_semantics::fixed_byte_storage_window(types.iter(), array, &empty)
            .unwrap()
            .length,
        0
    );
    let declaration = types.iter_mut().find(|row| row.id == array).unwrap();
    let terminal_psi::StructuralTypeShape::FixedArray { length, .. } = &mut declaration.shape
    else {
        unreachable!()
    };
    *length = terminal_psi::ArrayExtent::Literal(0);
    assert!(terminal_semantics::fixed_byte_storage_window(types.iter(), array, &[]).is_none());
}

#[test]
fn mutable_byte_stores_preserve_the_descriptor_and_its_bound() {
    for program in [
        "machine build_entry(bytes: @mutable [u8]) requires bytes.length > 0 { bytes[0] = 42; use(bytes[0], bytes.length); } machine use(value: u8, length: u64) {}",
        "machine prefix(bytes: @mutable [u8]) -> u8 requires bytes.length > 1 { bytes[0] = 7; 42 } machine build_entry(bytes: @mutable [u8]) requires bytes.length > 1 { bytes[1] = prefix(bytes); use(bytes[1]); } machine use(value: u8) {}",
    ] {
        match judge_build(program) {
            Ok(RouteVerdict::Accepted(_)) => {}
            Ok(RouteVerdict::Rejected {
                unproved,
                unestablished,
                conflicts,
                ..
            }) => {
                panic!(
                    "{program}: unproved={:?}; storage={:?}; conflicts={conflicts:?}",
                    unproved
                        .iter()
                        .map(|row| (&row.kind, &row.detail, &row.statement))
                        .collect::<Vec<_>>(),
                    unestablished
                        .iter()
                        .map(|row| &row.detail)
                        .collect::<Vec<_>>()
                );
            }
            other => panic!("{program}: {other:?}"),
        }
    }
}

#[test]
fn a_byte_store_needs_mutable_access_and_its_own_index_bound() {
    for program in [
        "machine build_entry(bytes: @mutable [u8]) { bytes[0] = 42; }",
        "machine build_entry(bytes: @mutable [u8]) requires bytes.length > 0 { bytes[1] = 42; }",
        "machine build_entry(other: @[u8], bytes: @mutable [u8]) requires other.length > 0 { bytes[0] = 42; }",
    ] {
        assert_eq!(verdict(program), "rejected", "{program}");
    }
    // Writing through a shared view is an access error, not a gap.
    let shared_store =
        verdict("machine build_entry(bytes: @[u8]) requires bytes.length > 0 { bytes[0] = 42; }");
    assert!(
        shared_store.starts_with("rejected:")
            && shared_store.contains("this place requires mutable source access"),
        "{shared_store}"
    );
    assert_eq!(
        verdict(
            "machine build_entry(bytes: @ @mutable [u8]) requires bytes.length > 0 { bytes[0] = 42; }"
        ),
        "rejected: store through shared descriptor storage while reading the body of `build_entry`"
    );
}

#[test]
fn a_byte_store_cannot_claim_another_measurement_or_access() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        "machine build_entry(bytes: @mutable [u8], other: @[u8]) requires bytes.length > 0 && other.length > 0 { let spare: [u8; 1] = [5]; bytes[0] = 42; }",
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    assert!(matches!(
        judge(Ok(elaborate())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    for fault in 0..4 {
        let mut changed = elaborate();
        let array_type = changed
            .module
            .types
            .structural_types
            .iter()
            .find(|row| {
                matches!(
                    row.shape,
                    terminal_psi::StructuralTypeShape::FixedArray { .. }
                )
            })
            .unwrap()
            .id;
        let machine = changed
            .module
            .machines
            .iter_mut()
            .find(|machine| {
                machine.operations().any(|operation| {
                    matches!(operation.kind, OperationKind::ByteSequenceWrite { .. })
                })
            })
            .unwrap();
        match fault {
            0 => {
                let other = machine.structural_parameters[1].place;
                let measurement = machine
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.operations)
                    .find(|operation| {
                        matches!(operation.kind, OperationKind::ByteSequenceLength { .. })
                    })
                    .unwrap();
                let OperationKind::ByteSequenceLength { source } = &mut measurement.kind else {
                    unreachable!()
                };
                source.place = other;
            }
            1 => {
                machine.structural_parameters[0].access =
                    terminal_psi::StructuralAccess::SharedBorrow
            }
            2 => {
                let store = machine
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.operations)
                    .find(|operation| {
                        matches!(operation.kind, OperationKind::ByteSequenceWrite { .. })
                    })
                    .unwrap();
                let OperationKind::ByteSequenceWrite { value, length, .. } = &mut store.kind else {
                    unreachable!()
                };
                *value = *length;
            }
            3 => {
                let array = machine
                    .structural_places
                    .iter()
                    .find(|place| {
                        matches!(place.kind,
                    semantic_vocabulary::StructuralPlaceKind::OperationResult { structural_type, .. }
                        if structural_type == array_type)
                    })
                    .unwrap()
                    .id;
                let measurement = machine
                    .blocks
                    .iter_mut()
                    .flat_map(|block| &mut block.operations)
                    .find(|operation| {
                        matches!(operation.kind, OperationKind::ByteSequenceLength { .. })
                    })
                    .unwrap();
                let OperationKind::ByteSequenceLength { source } = &mut measurement.kind else {
                    unreachable!()
                };
                source.place = array;
            }
            _ => unreachable!(),
        }
        assert!(
            !matches!(judge(Ok(changed)), Ok(RouteVerdict::Accepted(_))),
            "fault {fault} accepted"
        );
    }
}

#[test]
fn a_shared_reference_kept_across_a_byte_store_prevents_the_write() {
    let before = "machine build_entry(bytes: @mutable [u8]) requires bytes.length > 0 { let observed: @ @mutable [u8] = @bytes; observe(observed); bytes[0] = 42; } machine observe(value: @ @mutable [u8]) {}";
    assert_eq!(verdict(before), "accepted");
    let across = "machine build_entry(bytes: @mutable [u8]) requires bytes.length > 0 { let observed: @ @mutable [u8] = @bytes; bytes[0] = 42; observe(observed); } machine observe(value: @ @mutable [u8]) {}";
    let actual = verdict(across);
    assert!(actual.starts_with("rejected"), "{actual}");
}

#[test]
fn byte_store_array_backing_program_is_checked_without_changing_its_operations() {
    let program = include_str!(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/tests/fixtures/views/run/byte_view_store/main.omg"
    ))
    .replace("machine main()", "machine build_entry()");
    assert_eq!(verdict(&program), "accepted");
    let out_of_bounds = program.replace(
        "put(@mutable bytes[..], 1, 73)",
        "put(@mutable bytes[..], 3, 73)",
    );
    assert_ne!(out_of_bounds, program);
    assert_eq!(verdict(&out_of_bounds), "rejected");
}

#[test]
fn replacing_a_stored_view_does_not_preserve_its_previous_extent() {
    let program = r#"
        data Holder<'a> { bytes: @'a [u8]; }
        machine replace<'a>(holder: @mutable Holder<'a>) { holder.bytes = ""; }
        machine build_entry<'a>(holder: @mutable Holder<'a>) requires holder.bytes.length > 0 {
            replace(holder);
            let selected: @[u8] = holder.bytes[0..1];
        }
    "#;
    assert_eq!(verdict(program), "rejected");
}

#[test]
fn writes_through_array_views_retire_old_backing_facts_not_saved_values() {
    for write in [
        "mutate(@mutable bytes[..]);",
        "let view: @mutable [u8] = @mutable bytes[..]; view[0] = 0; count(view.length);",
    ] {
        let source = |observed| {
            format!(
                r#"
            machine mutate(bytes: @mutable [u8]) requires bytes.length > 0 {{ bytes[0] = 0; }}
            machine demand(value: u8) requires value == 17 {{}}
            machine count(extent: u64) requires extent == 3 {{}}
            machine build_entry() {{
                mutable bytes: [u8; 3] = [17, 42, 99];
                let saved: u8 = bytes[0];
                {write}
                demand({observed});
            }}
        "#
            )
        };
        // The old scalar remains exactly what was read before mutation.
        let saved = source("saved");
        assert_eq!(verdict(&saved), "accepted", "{saved}");
        // A later read of changed storage cannot reuse that old fact.
        let changed = source("bytes[0]");
        let refused = judge_build(&changed).unwrap();
        let call_requirement = matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })));
        assert!(
            call_requirement,
            "{write}: expected an unproved CallRequirement; verdict: {}",
            verdict(&changed)
        );
    }
}

#[test]
fn a_view_write_keeps_facts_about_sibling_fields() {
    let source = r#"
        data Packet { before: u8; bytes: [u8; 3]; after: u8; }
        machine mutate(bytes: @mutable [u8]) requires bytes.length > 0 { bytes[0] = 0; }
        machine before(value: u8) requires value == 17 {}
        machine after(value: u8) requires value == 99 {}
        machine build_entry() {
            mutable packet: Packet = Packet { before: 17, bytes: [17, 42, 99], after: 99 };
            mutate(@mutable packet.bytes[..]);
            before(packet.before);
            after(packet.after);
        }
    "#;
    assert_eq!(verdict(source), "accepted");
    let stale = source.replace("before(packet.before)", "before(packet.bytes[0])");
    assert!(
        verdict(&stale).starts_with("rejected"),
        "{}",
        verdict(&stale)
    );
}

#[test]
fn a_shared_array_view_cannot_observe_write_only_backing() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        "machine build_entry(bytes: @mutable [u8; 3]) { let view: @[u8] = @bytes[..]; }",
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    assert!(matches!(
        judge(Ok(elaborate())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    let mut changed = elaborate();
    let machine = changed
        .module
        .machines
        .iter_mut()
        .find(|machine| {
            machine.operations().any(|operation| {
                matches!(operation.kind, OperationKind::EstablishElementView { .. })
            })
        })
        .unwrap();
    machine.structural_parameters[0].access = terminal_psi::StructuralAccess::WriteOnlyBorrow;
    let refused = judge(Ok(changed)).unwrap();
    let category = match &refused {
        RouteVerdict::Accepted(_) => "accepted".to_owned(),
        RouteVerdict::Incomplete(_) => "incomplete".to_owned(),
        RouteVerdict::FallBack(refusal) => format!("fallback: {}", refusal.detail),
        RouteVerdict::Laws(_) | RouteVerdict::UnprovedLaws(_) => {
            "a mathematical signature".to_owned()
        }
        RouteVerdict::Rejected { conflicts, .. } => format!(
            "loan conflicts: {:?}",
            conflicts.iter().map(|row| row.conflict).collect::<Vec<_>>()
        ),
    };
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref conflicts, .. }
        if conflicts.iter().any(|row| row.conflict == crate::LoanConflict::AccessExceedsParent)),
        "expected the source loan authority check to refuse write-only observation: {category}"
    );
}

/// conformances.md, "Core equality acquisition": text is "compared by byte
/// content". The comparison is a Boolean like any other: a guard, an
/// operand of `&&`, an argument, a result.
#[test]
fn two_byte_views_are_compared_by_their_bytes() {
    for program in [
        "machine build_entry(path: @[u8]) { transition path == \"main.omg\" { true -> yes(), false -> no() } }
machine yes() { }
machine no() { }",
        "machine build_entry(left: @[u8], right: @[u8], count: u64) { use(left == right && count == 2, left != \"x\"); }
machine use(same: bool, other: bool) { }",
        "machine same(left: @[u8], right: @[u8]) -> bool { left == right }
machine build_entry(path: @[u8]) { use(same(path, \"main.omg\")); }
machine use(same: bool) { }",
    ] {
        assert_eq!(verdict(program), "accepted", "{program}");
    }
}

#[test]
fn dominating_byte_view_boolean_survives_conjunction_join_without_disjunction_exhaustion() {
    // Positive: `same = (left == right)` dominates the `&&` join, so the taken
    // arm of `same && count == 2` retains both `same == true` and `count == 2`,
    // and chaining a second byte comparison `left != "x"` stays bounded.
    let positive = r#"
machine build_entry(left: @[u8], right: @[u8], count: u64) {
    let same: bool = left == right;
    transition same && count == 2u64 {
        true -> finish(same, count, left != "x"),
        false -> skip()
    }
    machine finish(eq: bool, n: u64, other: bool)
    requires eq && n == 2u64
    {}
    machine skip() {}
}
"#;
    assert_eq!(verdict(positive), "accepted", "{positive}");

    // Chained conjunction over two byte comparisons plus a scalar equality.
    let chained = r#"
machine build_entry(left: @[u8], right: @[u8], count: u64) {
    let same: bool = left == right;
    let distinct: bool = left != "x";
    transition same && count == 2u64 && distinct {
        true -> finish(same, distinct, count),
        false -> skip()
    }
    machine finish(eq: bool, diff: bool, n: u64)
    requires eq && diff && n == 2u64
    {}
    machine skip() {}
}
"#;
    assert_eq!(verdict(chained), "accepted", "{chained}");

    // Negative twins: `||` establishes neither `same == true` nor `count == 2`
    // unconditionally. Keep the integer requirement separate so it is rejected
    // with `NoDerivation`, and also verify the Boolean requirement stays
    // unproved when `same` is not established.
    let negative_bool = positive.replace("same && count == 2u64", "same || count == 2u64");
    let refused_bool = judge_build(&negative_bool).unwrap();
    assert!(
        matches!(
            refused_bool,
            RouteVerdict::Rejected { ref unproved, .. } | RouteVerdict::Incomplete(ref unproved)
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                && row.statement.contains("finish"))
        ),
        "expected unproved requirement at finish, got: {refused_bool:?}"
    );

    let negative_count = negative_bool.replace("requires eq && n == 2u64", "requires n == 2u64");
    let refused_count = judge_build(&negative_count).unwrap();
    assert!(
        matches!(refused_count, RouteVerdict::Rejected { ref unproved, .. }
            if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. })
                && row.statement.contains("finish"))),
        "expected Rejected at finish for unproved count, got: {refused_count:?}"
    );
}

/// The lowered form of a comparison is the left view's measurement, the
/// right view's, and the comparison naming both, with nothing between. A
/// comparison that names another view's measurement, an operand it does not
/// read whole and shared, or a result that is no plain `bool` is not
/// accepted.
#[test]
fn byte_predicate_reads_keep_exact_measurements_and_shared_access() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    use terminal_psi::control_flow::ByteSequenceOperand;
    let typed = frontier_of(
        "machine product_entry() {}",
        "machine build_entry(left: @[u8], right: @[u8]) { use(left == right); }
machine use(same: bool) { }",
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    let observe = |elaboration: &mut crate::lowering::Elaboration, predicate, fault| {
        let operation = elaboration
            .module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceEqual { .. }))
            .unwrap();
        let OperationKind::ByteSequenceEqual { left, right } = &operation.kind else {
            unreachable!()
        };
        let mut operand = right.clone();
        let ByteSequenceOperand::Whole { source, length } = &mut operand else {
            panic!("the ordinary source produced a whole descriptor observation");
        };
        match fault {
            0 => {}
            1 => *length = left.length(),
            2 => source.access = terminal_psi::StructuralAccess::MutableBorrow,
            _ => unreachable!(),
        }
        // Keep the real result, surrounding measurements, source inputs and
        // source write log. Only the pure byte operation changes; it must
        // still derive no stores while checking the descriptor it observes.
        operation.kind = OperationKind::ByteSequencePredicate { operand, predicate };
    };
    for predicate in semantic_vocabulary::ByteSequencePredicate::ALL {
        let mut lowered = elaborate();
        observe(&mut lowered, predicate, 0);
        let accepted = judge(Ok(lowered)).unwrap();
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{accepted:?}"
        );
        for fault in [1, 2] {
            let mut changed = elaborate();
            observe(&mut changed, predicate, fault);
            let refusal = match judge(Ok(changed)) {
                Err(refusal) => refusal,
                other => panic!("a changed byte measurement/access must be refused: {other:?}"),
            };
            assert_eq!(
                refusal.reason,
                RefusalReason::ForeignIdentity,
                "{refusal:?}"
            );
            let detail = if fault == 1 { "measurement" } else { "shared" };
            assert!(refusal.detail.contains(detail), "{refusal:?}");
        }
    }
}

#[test]
fn a_byte_comparison_names_each_views_own_measurement() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    let typed = frontier_of(
        "machine product_entry() {}",
        "machine build_entry(left: @[u8], right: @[u8]) { use(left == right); }
machine use(same: bool) { }",
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    let compared = |elaboration: &crate::lowering::Elaboration| {
        elaboration
            .module
            .machines
            .iter()
            .flat_map(|machine| &machine.blocks)
            .flat_map(|block| block.operations.windows(3))
            .filter_map(|run| match (&run[0].kind, &run[1].kind, &run[2].kind) {
                (
                    OperationKind::ByteSequenceLength { source: first },
                    OperationKind::ByteSequenceLength { source: second },
                    OperationKind::ByteSequenceEqual { left, right },
                ) => Some(
                    first.place == left.source()
                        && second.place == right.source()
                        && first.place != second.place
                        && run[0].result.scalar_ref().map(|result| result.id)
                            == Some(left.length())
                        && run[1].result.scalar_ref().map(|result| result.id)
                            == Some(right.length()),
                ),
                _ => None,
            })
            .collect::<Vec<_>>()
    };
    let lowered = elaborate();
    assert_eq!(compared(&lowered), [true]);
    assert!(matches!(
        judge(Ok(lowered)).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    for fault in 0..4 {
        let mut changed = elaborate();
        let operation = changed
            .module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceEqual { .. }))
            .unwrap();
        let OperationKind::ByteSequenceEqual { left, right } = &mut operation.kind else {
            unreachable!()
        };
        use terminal_psi::control_flow::ByteSequenceOperand;
        let (
            ByteSequenceOperand::Whole {
                source: left_view,
                length: left_length,
            },
            ByteSequenceOperand::Whole {
                source: right_view,
                length: right_length,
            },
        ) = (left, right)
        else {
            unreachable!()
        };
        match fault {
            // Each view under the other one's measurement.
            0 => std::mem::swap(left_length, right_length),
            // One view compared with itself under the other's length.
            1 => right_view.place = left_view.place,
            2 => left_view.access = terminal_psi::StructuralAccess::MutableBorrow,
            3 => *right_length = *left_length,
            _ => unreachable!(),
        }
        assert!(
            !matches!(judge(Ok(changed)), Ok(RouteVerdict::Accepted(_))),
            "fault {fault} accepted"
        );
    }
}

/// A stored descriptor is compared through its exact field. Other operand
/// kinds still require the ordinary scalar/type rules.
#[test]
fn byte_field_comparisons_use_the_existing_readable_descriptor() {
    assert_eq!(
        verdict(
            "data Holder<'held> { path: @'held [u8]; }
machine build_entry<'held>(holder: @Holder<'held>) { use(holder.path == \"main.omg\"); }
machine use(same: bool) { }"
        ),
        "accepted"
    );
    assert_eq!(
        verdict(
            "machine build_entry(path: @[u8], count: u64) { use(path == count); }
machine use(same: bool) { }"
        ),
        "rejected: operator on an operand that is not a plain or policy-qualified scalar while \
         reading the body of `build_entry`"
    );
}

/// A match whose arms name the window's length, or the endpoints the window
/// was formed from, still indexes the window's last byte after the join. The
/// arm that read `window.length` crosses as `length == count - 0`; the read after
/// the join measures the same window again as `count - start`. Only
/// transport through that arrival equality relates the two.
fn last_byte_through_a_match(range: &str, requires: &str, arms: &str) -> RouteVerdict {
    let source = format!(
        "machine last_byte(items: @[u8], count: u64, flag: bool) -> u8
requires {requires} && count <= items.length
{{
    let window: @[u8] = @items[{range}];
    let length: u64 = match flag {{ {arms} }};
    window[length - 1]
}}
machine build_entry(path: @[u8]) {{ transition path.length > 2 {{ true -> use(last_byte(path, 2, true)), false -> none() }} }}
machine use(byte: u8) {{ }}
machine none() {{ }}"
    );
    judge_build(&source).unwrap()
}

#[test]
fn a_match_of_a_window_length_and_its_endpoint_keeps_the_last_byte_in_range() {
    for (range, requires, arms) in [
        (
            "0..count",
            "count > 0",
            "true -> window.length, false -> count",
        ),
        (
            "0..count",
            "count > 0",
            "true -> window.length, false -> window.length",
        ),
        (
            "1..count",
            "count > 1",
            "true -> window.length, false -> count - 1",
        ),
    ] {
        let verdict = last_byte_through_a_match(range, requires, arms);
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{range} / {arms}: {verdict:?}"
        );
    }
}

#[test]
fn a_match_arm_naming_the_backing_length_leaves_the_last_byte_unproved() {
    for (range, requires, arms) in [
        (
            "0..count",
            "count > 0",
            "true -> window.length, false -> items.length",
        ),
        (
            "1..count",
            "count > 1",
            "true -> window.length, false -> count",
        ),
    ] {
        let RouteVerdict::Rejected { unproved, .. } =
            last_byte_through_a_match(range, requires, arms)
        else {
            panic!("{range} / {arms} is accepted");
        };
        assert!(
            unproved.iter().any(|row| {
                matches!(row.kind, ObligationKind::CollectionRequirement { .. })
                    && row.cause == UnprovedCause::NoDerivation
                    && row.statement.contains("machine `last_byte`")
            }),
            "{range} / {arms}: {unproved:?}"
        );
    }
}

#[test]
fn a_call_guarantee_keeps_the_length_of_the_same_byte_window() {
    // The call's result and a later measurement denote the same descriptor
    // extent. A lower bound on the result alone cannot establish the index.
    for (start, minimum, requirement) in [
        (0, 0, ""),
        (0, 0, "requires window.length > 0"),
        (1, 1, "requires window.length > 0"),
    ] {
        for (comparison, expected) in [("==", "accepted"), (">=", "rejected")] {
            let source = format!(
                r#"
machine measure(window: @[u8]) -> u64
ensures result {comparison} window.length
{requirement}
{{ window.length }}

machine build_entry(items: @[u8], count: u64) -> u8
requires count > {minimum} && count <= items.length
{{
    let window: @[u8] = @items[{start}..count];
    let length: u64 = measure(window);
    window[length - 1]
}}
"#
            );
            assert_eq!(verdict(&source), expected, "{source}");
        }
    }
}

#[test]
fn loop_arrivals_prove_the_selected_views_own_extent() {
    const SOURCE: &str = r#"
machine build_entry(bytes: @[u8], other: @[u8], position: u64)
terminates?
requires position < bytes.length {
    let byte: u8 = scan(bytes, other, position);
}
machine scan(bytes: @[u8], other: @[u8], position: u64) -> u8
terminates?
requires position < bytes.length {
    transition { _ -> read(bytes, other, position) }
    machine read(bytes: @[u8], other: @[u8], position: u64) -> u8
    terminates?
    requires position < bytes.length {
        transition position > 0 {
            true -> scan(bytes, other, position - 1),
            false -> bytes[position]
        }
    }
}
"#;
    assert_eq!(verdict(SOURCE), "accepted");
    let sibling = SOURCE.replacen(
        "scan(bytes, other, position)",
        "scan(other, bytes, position)",
        1,
    );
    let refused = judge_build(&sibling).expect("the sibling-view program reaches checking");
    assert!(
        matches!(refused, RouteVerdict::Rejected { ref unproved, .. }
        if unproved.iter().any(|row| matches!(row.kind, ObligationKind::CallRequirement { .. } | ObligationKind::ArrivalInvariant { .. }))),
        "the first view's bound cannot establish a bound on its sibling"
    );
}

#[test]
fn field_byte_comparisons_retain_their_own_measurement_and_access() {
    use crate::tests::build_purpose::{frontier_of, package, roster, symbol};
    use terminal_psi::control_flow::ByteSequenceOperand;
    let typed = frontier_of(
        "machine product_entry() {}",
        "data Holder<'held> { left: @'held [u8]; right: @'held [u8]; }
machine build_entry<'held>(holder: @Holder<'held>) { use(holder.left == holder.right); }
machine use(same: bool) { }",
    );
    let entry = symbol(&typed, "build_entry");
    let elaborate = || {
        crate::lowering::elaborate_for(
            &typed,
            roster(
                &[entry],
                &[Some(package())],
                source_provenance::DependencyScope::Build,
            ),
            terminal_codec::TerminalPublication::Invocation,
        )
        .unwrap()
    };
    assert!(matches!(
        judge(Ok(elaborate())).unwrap(),
        RouteVerdict::Accepted(_)
    ));
    assert_eq!(verdict("data Token {}
data Holder<'held> { token: Token; path: @'held [u8]; }
machine take(token: Token) {}
machine build_entry<'held>(holder: Holder<'held>) { take(holder.token); use(holder.path == \"main.omg\"); }
machine use(same: bool) {}"), "accepted");
    for fault in 0..4 {
        let mut changed = elaborate();
        let operation = changed
            .module
            .machines
            .iter_mut()
            .flat_map(|machine| &mut machine.blocks)
            .flat_map(|block| &mut block.operations)
            .find(|operation| matches!(operation.kind, OperationKind::ByteSequenceEqual { .. }))
            .unwrap();
        let OperationKind::ByteSequenceEqual { left, right } = &mut operation.kind else {
            unreachable!()
        };
        let (
            ByteSequenceOperand::Field {
                source: left_source,
                field: left_field,
                length: left_length,
            },
            ByteSequenceOperand::Field {
                field: right_field,
                length: right_length,
                ..
            },
        ) = (left, right)
        else {
            panic!("both operands retain their fields")
        };
        match fault {
            0 => std::mem::swap(left_field, right_field),
            1 => std::mem::swap(left_length, right_length),
            2 => left_source.access = terminal_psi::StructuralAccess::MutableBorrow,
            3 => *left_field = semantic_vocabulary::StructuralFieldId::new(9999).unwrap(),
            _ => unreachable!(),
        }
        assert!(
            !matches!(judge(Ok(changed)), Ok(RouteVerdict::Accepted(_))),
            "fault {fault} accepted"
        );
    }
}

/// Adding a primitive byte domain is checked even when its result is unused.
/// Later destination facts cannot excuse a literal that fails introduction.
#[test]
fn a_qualified_byte_literal_still_proves_its_domain_at_introduction() {
    let program = r#"
        domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);
        machine build_entry() {
            let other: @[u8] in Path = "trusted" as +Path;
            let path: @[u8] in Path = "foo/bar" as +Path;
        }
    "#;
    match judge_build(program).unwrap() {
        RouteVerdict::Accepted(accepted) => accepted.publish_invocation().unwrap(),
        rejected => panic!("the literal must establish its own predicate: {rejected:?}"),
    };
    let invalid = program.replace("foo/bar", r"foo\x00bar");
    let rejected = judge_build(&invalid).unwrap();
    assert!(
        matches!(&rejected, RouteVerdict::Rejected { unestablished, .. }
        if unestablished.iter().any(|row| {
            matches!(row.at, Construct::Edge(_))
                && row.detail == "a byte transfer's source does not establish its primitive byte-domain qualifications"
        })),
        "the literal itself must establish no_nul: {rejected:?}"
    );
}

/// Both arrivals retain their own descriptor extent. A long arrival cannot
/// supply the short arrival's length, while both retain their byte domain.
#[test]
fn qualified_byte_arrivals_keep_each_backings_length_and_predicate() {
    let program = r#"
        domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);
        machine require_path(path: @[u8] in Path, position: u64)
        requires position <= path.length { }
        machine build_entry(flag: bool) {
            let selected: @[u8] in Path = match flag {
                true -> "foo/bar" as +Path,
                _ -> "other" as +Path
            };
            require_path(selected, 3);
        }
    "#;
    match judge_build(program).unwrap() {
        RouteVerdict::Accepted(accepted) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("both qualified arrivals have at least three bytes: {other:?}"),
    }
    let short = program.replace(r#""other" as +Path"#, r#""xy" as +Path"#);
    let rejected = judge_build(&short).unwrap();
    assert!(
        matches!(&rejected, RouteVerdict::Rejected {
            formations, violations, unproved, unestablished, conflicts, exceeded
        } if formations.is_empty() && violations.is_empty() && unestablished.is_empty()
            && conflicts.is_empty() && exceeded.is_empty() && !unproved.is_empty()
            && unproved.iter().all(|row| {
                matches!(row.kind, ObligationKind::CallRequirement { .. })
                    && row.statement.contains("for call require_path from build_entry")
                    && row.statement.contains("needs fact `position <= path.length`")
            })),
        "the short arrival must fail only its own length requirement: {rejected:?}"
    );
}

/// Whole-path calls and explicitly unqualified byte operations must observe
/// the same shared descriptor through nested helpers. Keep the mutable context
/// first so the path is the second input in the structural argument lane.
#[test]
fn nested_shared_path_calls_keep_their_predicate_and_extent() {
    let source = r#"
domain [u8]::Path requires |byte_observation|::no_nul(@self[..]);

data Context { code: i32; }
data UnitResult { case Ok; case Error(kind: i32); }

// The diagnostic keeps the caller's borrowed inputs and result shape. This
// pure leaf makes no filesystem or foreign-completion claim.
machine posix_filesystem_create_dir_existing(filesystem: @mutable Context, path: @[u8] in Path) -> UnitResult {
    UnitResult::Ok
}

machine posix_filesystem_mkall_walk(filesystem: @mutable Context, path: @[u8] in Path, i: u64, remaining: u64) -> UnitResult
terminates by remaining
{
    transition i < path.length && remaining > 0 {
        true -> inspect(filesystem, path, i, remaining),
        false -> posix_filesystem_create_dir_existing(filesystem, path)
    }
    machine inspect(filesystem: @mutable Context, path: @[u8] in Path, i: u64, remaining: u64) -> UnitResult
    requires i < path.length && remaining > 0
    terminates by remaining
    {
        transition (path as -Path)[i] == 47 {
            true -> create(filesystem, path, i, remaining),
            false -> posix_filesystem_mkall_walk(filesystem, path, i + 1, remaining - 1)
        }
    }
    machine create(filesystem: @mutable Context, path: @[u8] in Path, i: u64, remaining: u64) -> UnitResult
    requires i < path.length && remaining > 0
    terminates by remaining
    {
        let result: UnitResult = posix_filesystem_create_dir_existing(filesystem, (path as -Path)[0..i] as +Path);
        transition result {
            UnitResult::Error { kind } -> (UnitResult::Error { kind: kind }),
            UnitResult::Ok -> posix_filesystem_mkall_walk(filesystem, path, i + 1, remaining - 1)
        }
    }
}

machine build_entry(filesystem: @mutable Context, path: @[u8] in Path) {
    let result: UnitResult = posix_filesystem_mkall_walk(filesystem, path, 1, path.length);
}
"#;
    let result = judge_build(source)
        .unwrap_or_else(|failure| panic!("nested Path source preparation failed: {failure:#?}"));
    match result {
        RouteVerdict::Accepted(accepted) => {
            accepted.publish_invocation().unwrap();
        }
        other => panic!("nested Path calls must preserve their exact shared input: {other:#?}"),
    }
}

#[test]
fn whole_records_from_a_view_keep_their_index_bound_and_access() {
    let source = r#"
data Cell [copy] { before: u32; value: u32; after: u32; }
machine pick(cells: @[Cell], index: u64) -> u32 requires index < cells.length {
    let cell: Cell = cells[index];
    cell.value
}
machine entry() -> u32 {
    let cells: [Cell; 2] = [Cell { before: 11, value: 12, after: 13 }, Cell { before: 21, value: 22, after: 23 }];
    pick(@cells[..], 1u64)
}
"#;
    let check = |text: &str| {
        crate::tests::entryless::judged_typed_result(
            &crate::tests::boundary_calls::typed(text),
            false,
        )
    };
    let verdict = check(source);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "{verdict:?}"
    );
    let writing = source
        .replace("cells: @[Cell]", "cells: @mutable [Cell]")
        .replace("let cells: [Cell; 2]", "mutable cells: [Cell; 2]")
        .replace("pick(@cells[..]", "pick(@mutable cells[..]")
        .replace("let cell: Cell = cells[index];", "let view: @mutable [Cell] = @mutable cells[..];\n    view[index].value = 9u32;\n    let cell: Cell = view[index];");
    let verdict = check(&writing);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "the indexed write uses the actual retained descriptor permission: {verdict:?}"
    );
    let repeated = r#"
data Cell [copy] { before: u32; value: u32; after: u32; }
machine write(cells: @mutable [Cell], index: u64, steps: u64) -> u32
terminates by steps
requires index < cells.length && steps > 0u64
{
    cells[index].value = 9u32;
    cells[index].after = 10u32;
    transition steps > 1u64 {
        true -> write(cells, index, steps - 1u64),
        false -> cells[index].value
    }
}
machine entry() -> u32 {
    mutable cells: [Cell; 2] = [Cell { before: 11, value: 12, after: 13 }, Cell { before: 21, value: 22, after: 23 }];
    write(@mutable cells[..], 1u64, 2u64)
}
"#;
    let verdict = check(repeated);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "each field write retires only its actual temporary record address: {verdict:?}"
    );
    let bypass = writing.replace("view[index].value = 9u32;", "cells[index].value = 9u32;");
    let verdict = check(&bypass);
    assert!(
        matches!(&verdict, Ok(RouteVerdict::Rejected { conflicts, .. })
            if conflicts.iter().any(|conflict| matches!(conflict.conflict,
                crate::LoanConflict::ChangeWhileBorrowed
                | crate::LoanConflict::TwiceExclusive))),
        "the original owner cannot bypass its still-live view: {verdict:?}"
    );
    let missing = source.replace("index < cells.length", "index <= cells.length");
    let verdict = check(&missing);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Rejected { ref unproved, .. })
        if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CollectionRequirement { .. }))),
        "the record copy still owes its exact index bound: {verdict:?}"
    );
    let moving = source.replace("Cell [copy]", "Cell");
    let verdict = check(&moving);
    assert!(
        match &verdict {
            Ok(RouteVerdict::Rejected { violations, .. }) => violations.iter().any(|violation| {
                violation
                    .statement
                    .contains("copying a slice element requires a copyable element type")
            }),
            _ => false,
        },
        "a shared view cannot give away its affine element: {verdict:?}"
    );
}

#[test]
fn element_indexed_view_payload_loans_enforce_conflicts_and_access() {
    let source = r#"
data Cell [copy] { value: u32; }
data Window<'input> { values: @'input mutable [Cell]; }
machine inspect(values: @[Cell]) -> u32 {
    transition values.length == 1 {
        true -> read(values),
        false -> 0u32
    }
    machine read(values: @[Cell]) -> u32 requires values.length == 1 {
        values[0].value
    }
}
machine check(windows: @mutable [Window], original: @mutable [Cell; 1]) -> bool
requires windows.length == 2
{
    original[0].value = 9u32;
    let first: u32 = inspect(windows[0].values);
    let second: u32 = inspect(windows[1].values);
    first == 3u32 && second == 2u32 && original[0].value == 9u32
}
machine entry() -> bool {
    mutable original: [Cell; 1] = [Cell { value: 1u32 }];
    mutable neighbor: [Cell; 1] = [Cell { value: 2u32 }];
    mutable replacement: [Cell; 1] = [Cell { value: 3u32 }];
    mutable windows: [Window; 2] = [Window { values: @mutable original[..] }, Window { values: @mutable neighbor[..] }];
    windows[0].values = @mutable replacement[..];
    check(@mutable windows[..], @mutable original)
}
"#;
    let check = |text: &str| {
        crate::tests::entryless::judged_typed_result(
            &crate::tests::boundary_calls::typed(text),
            false,
        )
    };
    let verdict = check(source);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "element-indexed view payload calls should be accepted: {verdict:?}"
    );
    // Positive twin: reborrowing an element-indexed view and passing that
    // reborrow to a callee descends cleanly from the reborrow's loan.
    let reborrowed = source.replace(
        "let first: u32 = inspect(windows[0].values);",
        "let held: @mutable [Cell] = @mutable windows[0].values[..];\n    let first: u32 = inspect(held);",
    );
    let verdict = check(&reborrowed);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "reborrowing an element-indexed view should be accepted: {verdict:?}"
    );
    // Negative twin 1: reading an element-indexed view payload while an
    // exclusive reborrow of that same element-view payload is still live.
    let overlapping = source.replace(
        "let first: u32 = inspect(windows[0].values);",
        "let held: @mutable [Cell] = @mutable windows[0].values[..];\n    let first: u32 = inspect(windows[0].values);\n    let kept: u32 = inspect(held);",
    );
    let verdict = check(&overlapping);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. })
                if conflicts.iter().any(|conflict| matches!(
                    conflict.conflict,
                    crate::LoanConflict::ObserveWhileExclusive
                        | crate::LoanConflict::TwiceExclusive
                ))
        ),
        "live exclusive reborrow of element-indexed view must conflict with sibling read: {verdict:?}"
    );
    // Negative twin 2: a shared outer view cannot lend a mutable view payload.
    let escalate = r#"
data Cell [copy] { value: u32; }
data Window<'input> { values: @'input mutable [Cell]; }
machine entry(windows: @[Window]) -> u64 requires windows.length == 2 {
    let bad: @mutable [Cell] = @mutable windows[0].values[..];
    bad.length
}
"#;
    let verdict = check(escalate);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { violations, .. })
                if violations
                    .iter()
                    .any(|violation| violation.statement.contains("grants shared access only"))
        ),
        "shared outer element view must refuse mutable payload borrow: {verdict:?}"
    );
    // Negative twin 3: omitting slot replacement keeps `original` borrowed.
    let unretired = source.replace("    windows[0].values = @mutable replacement[..];\n", "");
    let verdict = check(&unretired);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. })
                if !conflicts.is_empty()
        ),
        "unretired element slot must keep original backing borrowed: {verdict:?}"
    );
}

#[test]
fn proved_fixed_array_index_retires_only_the_overwritten_slot() {
    let base = r#"
data Cell [copy] { value: u32; }
data Window<'input> { values: @'input mutable [Cell]; }
machine first_slot() -> i32 ensures result == 0 { 0 }
machine last_slot() -> i32 ensures result == 1 { 1 }
machine inspect(values: @[Cell]) -> u32 {
    transition values.length == 1 {
        true -> read(values),
        false -> 0u32
    }
    machine read(values: @[Cell]) -> u32 requires values.length == 1 {
        values[0].value
    }
}
machine check(windows: @mutable [Window], original: @mutable [Cell; 1]) -> bool
requires windows.length == 2
{
    original[0].value = 9u32;
    let first: u32 = inspect(windows[0].values);
    let second: u32 = inspect(windows[1].values);
    first == 3u32 && second == 2u32 && original[0].value == 9u32
}
machine entry() -> bool {
    let selected: i32 = first_slot();
    mutable original: [Cell; 1] = [Cell { value: 1u32 }];
    mutable neighbor: [Cell; 1] = [Cell { value: 2u32 }];
    mutable replacement: [Cell; 1] = [Cell { value: 3u32 }];
    mutable windows: [Window; 2] = [Window { values: @mutable original[..] }, Window { values: @mutable neighbor[..] }];
    windows[selected].values = @mutable replacement[..];
    check(@mutable windows[..], @mutable original)
}
"#;
    let check = |text: &str| {
        crate::tests::entryless::judged_typed_result(
            &crate::tests::boundary_calls::typed(text),
            false,
        )
    };
    let verdict = check(base);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "proved slot 0 view-field replacement must retire original: {verdict:?}"
    );

    // Negative twin 1: replacing proved slot 1 retires neighbor, leaving original borrowed.
    let wrong_slot = base.replace(
        "let selected: i32 = first_slot();",
        "let selected: i32 = last_slot();",
    );
    let verdict = check(&wrong_slot);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "replacing proved slot 1 must keep original borrowed: {verdict:?}"
    );

    // Negative twin 2: replacing an unproved runtime slot retires neither slot.
    let dynamic_slot = base.replace(
        "machine entry() -> bool {\n    let selected: i32 = first_slot();",
        "machine entry(selected: i32) -> bool requires selected >= 0 && selected < 2 {",
    );
    let verdict = check(&dynamic_slot);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "unproved runtime index must stay conservative and keep original borrowed: {verdict:?}"
    );

    // Negative twin 3: replacement remains borrowed through slot 0 after the store.
    let mutate_replacement = base.replace(
        "    check(@mutable windows[..], @mutable original)",
        "    replacement[0].value = 5u32;\n    check(@mutable windows[..], @mutable original)",
    );
    let verdict = check(&mutate_replacement);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "stored replacement must remain borrowed while windows is live: {verdict:?}"
    );

    // Negative twin 4: disjoint neighbor slot 1 remains borrowed after slot 0 is overwritten.
    let mutate_neighbor = base.replace(
        "    check(@mutable windows[..], @mutable original)",
        "    neighbor[0].value = 5u32;\n    check(@mutable windows[..], @mutable original)",
    );
    let verdict = check(&mutate_neighbor);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "disjoint sibling slot 1 must remain borrowed after slot 0 replacement: {verdict:?}"
    );

    // Whole-element structural store (`StoreStructuralField`) with proved slot 0
    // retires original, and its negative twin with slot 1 still rejects.
    let whole_element = base.replace(
        "windows[selected].values = @mutable replacement[..];",
        "windows[selected] = Window { values: @mutable replacement[..] };",
    );
    let verdict = check(&whole_element);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "proved slot 0 whole-element store must retire original: {verdict:?}"
    );
    let whole_element_wrong = whole_element.replace(
        "let selected: i32 = first_slot();",
        "let selected: i32 = last_slot();",
    );
    let verdict = check(&whole_element_wrong);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "proved slot 1 whole-element store must keep original borrowed: {verdict:?}"
    );
}

#[test]
fn caller_storage_view_replacement_enforces_stored_effect_loans() {
    let base = r#"
data Cell [copy] { value: u32; }
data Window<'input> { values: @'input mutable [Cell]; }
machine replace<'carrier, 'input>(
    windows: @'carrier mutable [Window<'input>],
    slot: i32,
    replacement: @'input mutable [Cell]
) requires windows.length == 2 && slot == 0 {
    windows[slot].values = replacement;
}
machine inspect(values: @[Cell]) -> u32 {
    transition values.length == 1 {
        true -> read(values),
        false -> 0u32
    }
    machine read(values: @[Cell]) -> u32 requires values.length == 1 {
        values[0].value
    }
}
machine inspect_windows(windows: @mutable [Window]) -> bool
requires windows.length == 2
{
    let first: u32 = inspect(windows[0].values);
    let second: u32 = inspect(windows[1].values);
    first == 3u32 && second == 2u32
}
machine entry() -> bool {
    mutable original: [Cell; 1] = [Cell { value: 1u32 }];
    mutable neighbor: [Cell; 1] = [Cell { value: 2u32 }];
    mutable replacement: [Cell; 1] = [Cell { value: 3u32 }];
    mutable windows: [Window; 2] = [Window { values: @mutable original[..] }, Window { values: @mutable neighbor[..] }];
    replace(@mutable windows[..], 0, @mutable replacement[..]);
    inspect_windows(@mutable windows[..])
}
"#;
    let check = |text: &str| {
        crate::tests::entryless::judged_typed_result(
            &crate::tests::boundary_calls::typed(text),
            false,
        )
    };
    let verdict = check(base);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "calling replace through a view parameter should pass with checked stored effects: {verdict:?}"
    );

    // Negative twin 1: mutating replacement while windows holds it via `replace`.
    let mutate_replacement = base.replace(
        "    inspect_windows(@mutable windows[..])",
        "    replacement[0].value = 5u32;\n    inspect_windows(@mutable windows[..])",
    );
    let verdict = check(&mutate_replacement);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "replacement stored via callee must stay borrowed while windows is live: {verdict:?}"
    );

    // Negative twin 2: incoming mutable view passed into `replace` cannot be
    // aliased by direct writes while `windows` still holds it.
    let incoming_alias = base.replace(
        r#"machine entry() -> bool {
    mutable original: [Cell; 1] = [Cell { value: 1u32 }];
    mutable neighbor: [Cell; 1] = [Cell { value: 2u32 }];
    mutable replacement: [Cell; 1] = [Cell { value: 3u32 }];
    mutable windows: [Window; 2] = [Window { values: @mutable original[..] }, Window { values: @mutable neighbor[..] }];
    replace(@mutable windows[..], 0, @mutable replacement[..]);
    inspect_windows(@mutable windows[..])
}"#,
        r#"machine entry<'a>(ext1: @'a mutable [Cell], ext2: @'a mutable [Cell], ext3: @'a mutable [Cell]) -> bool
requires ext1.length == 1 && ext2.length == 1 && ext3.length == 1
{
    mutable windows: [Window<'a>; 2] = [Window { values: ext1 }, Window { values: ext2 }];
    replace(@mutable windows[..], 0, ext3);
    ext3[0].value = 5u32;
    inspect_windows(@mutable windows[..])
}"#,
    );
    let verdict = check(&incoming_alias);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "incoming mutable view stored via callee must conflict with direct writes: {verdict:?}"
    );

    // Negative twin 3: view-parameter replacement is a weak element update,
    // so `original` must stay conservatively borrowed while `windows` is live.
    let mutate_original = base.replace(
        "    inspect_windows(@mutable windows[..])",
        "    original[0].value = 9u32;\n    inspect_windows(@mutable windows[..])",
    );
    let verdict = check(&mutate_original);
    assert!(
        matches!(
            &verdict,
            Ok(RouteVerdict::Rejected { conflicts, .. }) if !conflicts.is_empty()
        ),
        "view-parameter replacement must conservatively keep original borrowed: {verdict:?}"
    );

    // Negative twin 4: storing a local array view into caller window storage
    // must be rejected (cannot escape local storage through caller view).
    let local_escape = r#"
data Cell [copy] { value: u32; }
data Window<'input> { values: @'input mutable [Cell]; }
machine bad_replace<'carrier, 'input>(
    windows: @'carrier mutable [Window<'input>],
    slot: i32
) requires windows.length == 2 && slot == 0 {
    mutable local_cells: [Cell; 1] = [Cell { value: 9u32 }];
    windows[slot].values = @mutable local_cells[..];
}
"#;
    let verdict = check(local_escape);
    assert!(
        !matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "storing local storage into caller window element must be rejected: {verdict:?}"
    );
}

#[test]
fn direct_incoming_byte_view_field_writes_prove_exact_elements_only() {
    let base = r#"
data Frame<'buffer> {
    output: @'buffer mutable [u8];
}

machine write_header<'buffer>(frame: Frame<'buffer>, tag: u8, payload: u8) -> Frame<'buffer>
requires frame.output.length >= 2u64
ensures result.output.length >= 2u64 && result.output[0u64] == tag && result.output[1u64] == payload
{
    frame.output[0u64] = tag;
    frame.output[1u64] = payload;
    Frame { output: frame.output }
}
"#;
    let check = |text: &str| {
        crate::tests::entryless::judged_typed_result(
            &crate::tests::boundary_calls::typed(text),
            false,
        )
    };
    let verdict = check(base);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Accepted(_))),
        "direct writes to distinct constant indices on an incoming view field must prove ensures: {verdict:?}"
    );

    // Negative twin 1: writing a different byte to index 1 must not satisfy
    // the postcondition claiming index 1 equals `payload`.
    let wrong_value = base.replace(
        "    frame.output[1u64] = payload;",
        "    frame.output[1u64] = tag;",
    );
    let verdict = check(&wrong_value);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "mismatched constant-index write must be refused: {verdict:?}"
    );

    // Negative twin 2: a subsequent write at a runtime index must invalidate
    // the earlier constant-index byte fact.
    let clobbered = r#"
data Frame<'buffer> {
    output: @'buffer mutable [u8];
}

machine write_header<'buffer>(frame: Frame<'buffer>, tag: u8, payload: u8, idx: u64) -> Frame<'buffer>
requires frame.output.length >= 2u64 && idx < frame.output.length
ensures result.output.length >= 2u64 && result.output[0u64] == tag && result.output[1u64] == payload
{
    frame.output[0u64] = tag;
    frame.output[1u64] = payload;
    frame.output[idx] = 0u8;
    Frame { output: frame.output }
}
"#;
    let verdict = check(clobbered);
    assert!(
        matches!(verdict, Ok(RouteVerdict::Rejected { ref unproved, .. }) if !unproved.is_empty()),
        "runtime-indexed write must invalidate prior constant-index byte facts: {verdict:?}"
    );
}

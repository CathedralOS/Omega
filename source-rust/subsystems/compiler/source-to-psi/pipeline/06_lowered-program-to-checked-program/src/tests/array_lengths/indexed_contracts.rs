//! Indexed contract observations retain their storage, selector and observation point.
use super::*;

#[test]
fn an_indexed_element_contract_needs_the_count_of_its_own_view() {
    for carrier in ["u32", "u8"] {
        for (bound, admitted) in [
            ("slot < first.length", true),
            ("slot < second.length", false),
        ] {
            let source = format!(
                "machine entry(first: @[{carrier}], second: @[{carrier}], slot: u64) -> {carrier}
                requires {bound}
                requires first[slot] == 7{carrier}
                {{ 7{carrier} }}"
            );
            let verdict = judge(Ok(concrete_array_form(&source))).unwrap();
            assert_eq!(
                matches!(verdict, RouteVerdict::Accepted(_)),
                admitted,
                "{carrier} with {bound}: {verdict:?}"
            );
        }
    }
}

#[test]
fn a_guarded_view_element_supplies_only_its_own_call_observation() {
    for carrier in ["u8", "u32"] {
        let source = format!(
            "machine take(view: @[{carrier}], i: u64) -> {carrier}
             requires i < view.length
             requires view[i] == 47{carrier}
             {{ view[i] }}
             machine entry(left: @[{carrier}], right: @[{carrier}], i: u64, j: u64) -> {carrier}
             requires i < left.length && i < right.length && j < left.length
             {{
                 match left[i] == 47{carrier} {{
                     true -> take(left, i),
                     false -> 0{carrier},
                 }}
             }}"
        );
        let accepted = judge(Ok(concrete_array_form(&source))).unwrap();
        assert!(
            matches!(accepted, RouteVerdict::Accepted(_)),
            "{carrier}: {accepted:?}"
        );
        let mutable = source.replace("entry(left: @[", "entry(left: @mutable [");
        let observing = format!(
            "machine inspect(left: @mutable [{carrier}], i: u64) requires i < left.length {{}}"
        );
        let mutating = format!(
            "machine replace(left: @mutable [{carrier}], i: u64) requires i < left.length {{ left[i] = 0{carrier}; }}"
        );
        for (case, program) in [
            ("mutable input", mutable.clone()),
            ("read-only call", format!("{observing} {}", mutable.replace("take(left, i)", "{ inspect(left, i); take(left, i) }"))),
            ("fresh guard", mutable.replace("take(left, i)", &format!("{{ left[i] = 0{carrier}; match left[i] == 47{carrier} {{ true -> take(left, i), false -> 0{carrier}, }} }}"))),
        ] {
            let checked = judge(Ok(concrete_array_form(&program))).unwrap();
            assert!(matches!(checked, RouteVerdict::Accepted(_)), "{carrier} with {case}: {checked:?}");
        }
        for (case, changed) in [
            (
                "other view",
                source.replace("take(left, i)", "take(right, i)"),
            ),
            (
                "other index",
                source.replace("take(left, i)", "take(left, j)"),
            ),
            (
                "a call that overwrites the cell",
                format!(
                    "{mutating} {}",
                    mutable.replace("take(left, i)", "{ replace(left, i); take(left, i) }")
                ),
            ),
            (
                "overwritten cell",
                mutable.replace(
                    "take(left, i)",
                    &format!("{{ left[i] = 0{carrier}; take(left, i) }}"),
                ),
            ),
        ] {
            let refused = judge(Ok(concrete_array_form(&changed))).unwrap();
            assert!(
                matches!(&refused, RouteVerdict::Rejected { unproved, .. }
                if unproved.iter().any(|failure| matches!(
                    failure.kind, ObligationKind::CallRequirement { .. }
                ) && failure.statement.contains("call take from entry")
                    && failure.statement.contains("view[i] == 47"))),
                "{carrier} with {case} did not refuse the indexed requirement at take"
            );
        }
    }
}

#[test]
fn separate_literal_instructions_select_the_same_view_cell() {
    for carrier in ["u8", "u32"] {
        let source = format!(
            "machine take(view: @[{carrier}], i: u64) -> {carrier}
             requires i < view.length
             requires view[i] == 47{carrier}
             {{ view[i] }}
             machine entry(input: @mutable [{carrier}]) -> {carrier}
             requires 1u64 < input.length {{
                 let mutable view: @mutable [{carrier}] = @mutable input[0u64..];
                 match 1u64 < view.length {{
                     true -> match view[0u64] == 47{carrier} {{
                         true -> {{ take(view, 0u64) }}, false -> 0{carrier},
                     }}, false -> 0{carrier},
                 }}
             }}"
        );
        for (body, expected) in [
            (source.clone(), true),
            (
                source.replace("take(view, 0u64)", "take(view, 1u64)"),
                false,
            ),
            (
                source.replace(
                    "take(view, 0u64)",
                    &format!("view[0u64] = 0{carrier}; take(view, 0u64)"),
                ),
                false,
            ),
        ] {
            let verdict = judge(Ok(concrete_array_form(&body))).unwrap();
            if expected {
                assert!(matches!(verdict, RouteVerdict::Accepted(_)), "{verdict:?}");
            } else {
                assert!(
                    matches!(verdict, RouteVerdict::Rejected { ref unproved, .. } if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. }))),
                    "{verdict:?}"
                );
            }
        }
    }
}

#[test]
fn a_constant_subscript_in_a_clause_requires_its_own_observed_cell() {
    for carrier in ["u8", "u32"] {
        let source = format!(
            "machine take(view: @[{carrier}]) -> {carrier}
             requires 0u64 < view.length
             requires view[0u64] == 47{carrier}
             {{ view[0u64] }}
             machine entry(view: @[{carrier}]) -> {carrier} {{
                 match 1u64 < view.length {{
                     true -> match view[0u64] == 47{carrier} {{
                         true -> take(view), false -> 0{carrier},
                     }}, false -> 0{carrier},
                 }}
             }}"
        );
        let verdict = judge(Ok(concrete_array_form(&source))).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{carrier}: {verdict:?}"
        );
        let wrong_cell = source.replace("match view[0u64]", "match view[1u64]");
        let verdict = judge(Ok(concrete_array_form(&wrong_cell))).unwrap();
        assert!(
            matches!(&verdict, RouteVerdict::Rejected { unproved, .. }
            if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. }) && failure.statement.contains("view[0]"))),
            "{carrier}: {verdict:?}"
        );
    }
}

#[test]
fn equivalent_checked_selectors_locate_the_observed_cell() {
    for carrier in ["u8", "u32"] {
        let source = format!(
            "machine take(view: @[{carrier}], j: u64) -> {carrier}
             requires j < view.length
             requires view[j] == 47{carrier}
             {{ view[j] }}
             machine entry(view: @mutable [{carrier}], i: u64) -> {carrier} {{
                 match i +% 1u64 < view.length && i +% 2u64 < view.length {{
                     true -> match view[i +% 1u64] == 47{carrier} {{
                         true -> {{ take(view, i +% 1u64) }}, false -> 0{carrier},
                     }}, false -> 0{carrier},
                 }}
             }}"
        );
        let verdict = judge(Ok(concrete_array_form(&source))).unwrap();
        assert!(
            matches!(verdict, RouteVerdict::Accepted(_)),
            "{carrier}: {verdict:?}"
        );
        for changed in [
            source.replace("take(view, i +% 1u64)", "take(view, i +% 2u64)"),
            source.replace(
                "take(view, i +% 1u64)",
                &format!(
                    "let slot: u64 = i +% 1u64; view[slot] = 0{carrier}; take(view, i +% 1u64)"
                ),
            ),
        ] {
            let verdict = judge(Ok(concrete_array_form(&changed))).unwrap();
            assert!(
                matches!(&verdict, RouteVerdict::Rejected { unproved, .. } | RouteVerdict::Incomplete(unproved)
                if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::CallRequirement { .. }) && failure.statement.contains("view[j]"))),
                "{carrier}: {verdict:?}"
            );
        }
    }
}

#[test]
fn a_normal_return_must_match_the_cell_at_completion() {
    for carrier in ["u8", "u32"] {
        let source = format!(
            "machine entry(left: @[{carrier}], right: @[{carrier}], i: u64, j: u64) -> {carrier}
             requires i < left.length && i < right.length && j < left.length
             ensures result == left[i]
             {{ left[i] }}"
        );
        let mutable = source
            .replace("left: @[", "left: @mutable [")
            .replace("ensures result", "ensures i < left.length\nensures result");
        for (program, same) in [
            (source.clone(), true),
            (
                mutable.replace(
                    "{ left[i] }",
                    &format!("{{ left[i] = 0{carrier}; left[i] }}"),
                ),
                true,
            ),
            (source.replace("{ left[i] }", "{ right[i] }"), false),
            (source.replace("{ left[i] }", "{ left[j] }"), false),
            (
                mutable.replace(
                    "{ left[i] }",
                    &format!("{{ let before: {carrier} = left[i]; left[i] = 0{carrier}; before }}"),
                ),
                false,
            ),
        ] {
            let verdict = judge(Ok(concrete_array_form(&program))).unwrap();
            if same {
                assert!(
                    matches!(verdict, RouteVerdict::Accepted(_)),
                    "{carrier}: {verdict:?}"
                );
            } else {
                assert!(
                    matches!(verdict, RouteVerdict::Rejected { ref unproved, .. }
                    if unproved.iter().any(|failure| matches!(failure.kind, ObligationKind::NormalGuarantee { .. }))),
                    "expected refusal of the normal guarantee in {program}: {verdict:?}"
                );
            }
        }
    }
}

#[test]
fn a_write_through_a_borrowed_window_retires_its_preceding_read() {
    for carrier in ["u8", "u32"] {
        for written in ["view", "@mutable view[0u64..]"] {
            let source = format!(
                "machine replace(view: @mutable [{carrier}], i: u64)
                 {{ match i < view.length {{
                     true -> {{ view[i] = 0{carrier}; }}, false -> {{}},
                 }} }}
                 machine take(view: @[{carrier}], i: u64) -> {carrier}
                 requires i < view.length
                 requires view[i] == 47{carrier}
                 {{ view[i] }}
                 machine entry(left: @mutable [{carrier}], i: u64) -> {carrier} {{
                     let mutable view: @mutable [{carrier}] = @mutable left[0u64..];
                     match i < view.length {{
                         true -> match view[i] == 47{carrier} {{
                             true -> {{ replace({written}, i); take(view, i) }},
                             false -> 0{carrier},
                         }},
                         false -> 0{carrier},
                     }}
                 }}"
            );
            let verdict = judge(Ok(concrete_array_form(&source))).unwrap();
            assert!(
                matches!(&verdict, RouteVerdict::Rejected { unproved, .. }
                    if unproved.iter().any(|failure| matches!(failure.kind,
                        ObligationKind::CallRequirement { .. })
                        && failure.statement.contains("call take from entry")
                        && failure.statement.contains("view[i] == 47"))),
                "the {carrier} read survived a write through {written}: {verdict:?}"
            );
            let fresh = source.replace(
                "take(view, i)",
                &format!(
                    "match view[i] == 47{carrier} {{ true -> take(view, i), false -> 0{carrier}, }}"
                ),
            );
            let checked = judge(Ok(concrete_array_form(&fresh))).unwrap();
            assert!(
                matches!(checked, RouteVerdict::Accepted(_)),
                "a fresh {carrier} read after the write through {written}: {checked:?}"
            );
        }
    }
}

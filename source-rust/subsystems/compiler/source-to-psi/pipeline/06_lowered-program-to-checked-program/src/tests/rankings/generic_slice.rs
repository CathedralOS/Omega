//! A nested tail call forwards the enclosing const argument of its slice element.
use super::*;

const WALK: &str = r#"use {omega}/language/core/nat.omg;
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items.length -> |nat|::Nat::Descending
{
    transition items.length > 0u64 {
        true -> head(items, count), false -> count
    }
    machine head(items: @[Binding<Capacity>], count: u64) -> u64
    requires items.length > 0u64
    {
        walk::<Capacity>(@items[1u64..], count +% items[0u64].code)
    }
}
"#;

fn generic_form(source: &str) -> crate::lowering::Elaboration {
    let typed = typed_with_ranking_catalog(source);
    let prepared = crate::preparation::prepare_typed_trees(typed, &[], &[]).unwrap();
    let walk = prepared
        .trees()
        .machines()
        .iter()
        .find(|machine| machine.name.as_str() == "walk")
        .unwrap()
        .symbol;
    crate::lowering::elaborate_generic(prepared.trees(), walk).unwrap()
}

#[test]
fn nested_slice_walk_preserves_its_element_argument_and_proves_descent() {
    let form = generic_form(WALK);
    let checked = judge(Ok(form)).unwrap();
    assert!(matches!(checked, RouteVerdict::Accepted(_)), "{checked:?}");
}

#[test]
fn a_folded_call_requires_its_own_nominal_type_correspondence() {
    let mut form = generic_form(WALK);
    let position = form
        .nominal_calls
        .iter()
        .position(|row| matches!(row.site, terminal_psi::CallSite::Edge(_)))
        .expect("generic loop has a folded call");
    let removed = form.nominal_calls.remove(position);
    let refusal = crate::nominal_calls::validate(&form).unwrap_err();
    assert_eq!(
        refusal.site.in_machine(),
        Some((removed.caller, removed.site.into()))
    );
}

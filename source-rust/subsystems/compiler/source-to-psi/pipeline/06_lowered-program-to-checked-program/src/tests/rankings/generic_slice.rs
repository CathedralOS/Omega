//! A nested tail call forwards the enclosing const argument of its slice element.
use super::*;

const WALK: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../source-rust/application/tests/fixtures/generics/run/ranked_nested_slice/main.omg"
));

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

#[test]
fn a_folded_call_checks_the_constant_carried_by_its_jump() {
    let mut form = generic_form(WALK);
    let row = form
        .nominal_calls
        .iter_mut()
        .find(|row| matches!(row.site, terminal_psi::CallSite::Edge(_)))
        .expect("the helper forwards its enclosing constant");
    let at = (row.caller, row.site.into());
    let binding = row.const_arguments.first_mut().unwrap();
    let carrier = binding.actual.scalar_type().as_integer().unwrap();
    binding.actual = ScalarTerm::integer(carrier, IntegerValue::Unsigned(19)).unwrap();
    let refusal = crate::nominal_calls::validate(&form).unwrap_err();
    assert_eq!(refusal.site.in_machine(), Some(at));
}

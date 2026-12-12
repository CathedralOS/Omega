//! A nested tail call forwards the enclosing const argument of its slice element.
use super::*;

const WALK: &str = include_str!(concat!(
    env!("CARGO_MANIFEST_DIR"),
    "/../../../../../../application/tests/fixtures/generics/run/ranked_nested_slice/main.omg"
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
    let expected_site = Some((removed.caller, removed.site.into()));
    let direct = crate::discharge(&mut form, &mut Default::default())
        .err()
        .unwrap();
    assert_eq!(direct.site.in_machine(), expected_site);
    let checking = crate::prepare_contract_checking(&mut form, &mut Default::default())
        .err()
        .unwrap();
    assert_eq!(checking.site.in_machine(), expected_site);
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

#[test]
fn two_toplevel_generic_slice_walk_proves_descent() {
    let source = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
{
    transition items.length > 0u64 {
        true -> step::<Capacity>(items, count), false -> count
    }
}
machine step<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
requires items.length > 0u64
{
    walk::<Capacity>(@items[1u64..], count +% items[0u64].code)
}
"#;
    let form = generic_form(source);
    let checked = judge(Ok(form)).unwrap();
    assert!(matches!(checked, RouteVerdict::Accepted(_)), "{checked:?}");
}

#[test]
fn two_toplevel_generic_slice_walk_rejects_nonshrinking_recursion() {
    let source = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
{
    transition items.length > 0u64 {
        true -> step::<Capacity>(items, count), false -> count
    }
}
machine step<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
requires items.length > 0u64
{
    walk::<Capacity>(@items[..], count +% items[0u64].code)
}
"#;
    let form = generic_form(source);
    let checked = judge(Ok(form)).unwrap();
    assert!(
        matches!(checked, RouteVerdict::Rejected { ref unproved, .. } if !unproved.is_empty()),
        "{checked:?}"
    );
}

#[test]
fn nested_slice_walk_with_const_sized_element_proves_descent() {
    let source = r#"
data Binding<const Capacity: u64> [copy] { codes: [u64; Capacity]; }
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], count: u64) -> u64
terminates by items -> Slice::Length
requires Capacity >= 1u64
{
    transition items.length > 0u64 {
        true -> head(items, count), false -> done(count)
    }
    machine head(items: @[Binding<Capacity>], count: u64) -> u64
    requires Capacity >= 1u64 && items.length > 0u64
    {
        let b: Binding<Capacity> = items[0u64];
        transition { _ -> walk::<Capacity>(@items[1u64..], count +% b.codes[0u64]) }
    }
    machine done(count: u64) -> u64 { count }
}
"#;
    let form = generic_form(source);
    let checked = judge(Ok(form)).unwrap();
    assert!(matches!(checked, RouteVerdict::Accepted(_)), "{checked:?}");
}

#[test]
fn nested_mutable_slice_walk_preserves_const_element_and_proves_descent() {
    let source = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
machine walk<const Capacity: u64>(items: @mutable [Binding<Capacity>], delta: u64)
terminates by items -> Slice::Length
{
    transition items.length > 0u64 {
        true -> head(items, delta), false -> done()
    }
    machine head(items: @mutable [Binding<Capacity>], delta: u64)
    requires items.length > 0u64
    {
        items[0u64].code = items[0u64].code +% delta;
        transition { _ -> walk::<Capacity>(@mutable items[1u64..], delta) }
    }
    machine done() {}
}
"#;
    let form = generic_form(source);
    let checked = judge(Ok(form)).unwrap();
    assert!(matches!(checked, RouteVerdict::Accepted(_)), "{checked:?}");
}

#[test]
fn nested_slice_walk_with_const_sized_helper_borrow_proves_descent() {
    let source = r#"
data Binding<const Capacity: u64> [copy] { code: u64; }
data Boxed<const Capacity: u64> { items: [u64; Capacity]; }
machine apply<const Capacity: u64>(b: Binding<Capacity>, dst: @mutable Boxed<Capacity>)
requires Capacity >= 1u64
{
    dst.items[0u64] = dst.items[0u64] +% b.code;
}
machine walk<const Capacity: u64>(items: @[Binding<Capacity>], dst: @mutable Boxed<Capacity>)
terminates by items -> Slice::Length
requires Capacity >= 1u64
{
    transition items.length > 0u64 {
        true -> head(items, dst), false -> done()
    }
    machine head(items: @[Binding<Capacity>], dst: @mutable Boxed<Capacity>)
    requires Capacity >= 1u64 && items.length > 0u64
    {
        let b: Binding<Capacity> = items[0u64];
        apply::<Capacity>(b, dst);
        transition { _ -> walk::<Capacity>(@items[1u64..], dst) }
    }
    machine done() {}
}
"#;
    let form = generic_form(source);
    let checked = judge(Ok(form)).unwrap();
    assert!(matches!(checked, RouteVerdict::Accepted(_)), "{checked:?}");
}

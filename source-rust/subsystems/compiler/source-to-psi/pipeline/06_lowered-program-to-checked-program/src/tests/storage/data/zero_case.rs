//! What zero storage of a sum means, asked by a contract. data_and_literals.md:
//! "The ordinary zero representation of a sum selects the first declared
//! case and a recursively zeroed payload." codecs.md calls a clause that
//! relies on it a home-representation obligation: "A layout that violates an
//! authored representation obligation rejects where that obligation is
//! declared." `core/option.omg` states one for `Optional<T>`.

use super::erased_fields::verdict;

const MAYBE: &str = "data Maybe<T> { case None; case Some(value: T); }\n";

/// The first declared case holds of the zero value, at any type argument.
#[test]
fn the_zero_value_of_a_sum_is_in_its_first_declared_case() {
    assert_eq!(
        verdict(&format!(
            "{MAYBE}machine zero_is_none<T>() ensures zero_value::<Maybe<T>>() in Maybe::None {{}}
machine main() {{}}"
        )),
        "accepted"
    );
}

/// The twin names the second case, one input apart. The clause is false, so
/// the machine that declares it cannot establish it.
#[test]
fn the_zero_value_of_a_sum_is_in_no_later_case() {
    let refused = verdict(&format!(
        "{MAYBE}machine zero_is_some<T>() ensures zero_value::<Maybe<T>>() in Maybe::Some {{}}
machine main() {{}}"
    ));
    assert!(refused.starts_with("unproved:"), "{refused}");
}

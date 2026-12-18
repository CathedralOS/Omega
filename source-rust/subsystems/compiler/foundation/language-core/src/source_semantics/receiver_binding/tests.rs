// Unit tests confirming `is_self_receiver` matches only the exact `self`
// keyword.

use super::is_self_receiver;

#[test]
fn only_the_bare_keyword_spells_the_receiver() {
    assert!(is_self_receiver("self"));
    assert!(!is_self_receiver("selfish"));
    assert!(!is_self_receiver("main"));
    assert!(!is_self_receiver(""));
}

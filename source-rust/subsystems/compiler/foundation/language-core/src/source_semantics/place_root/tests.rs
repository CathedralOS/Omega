// Unit tests verifying `place_field` splits only exact root-prefixed member
// paths and rejects bare roots or shared-prefix identifiers.

use super::place_field;

#[test]
fn place_field_takes_apart_only_labels_rooted_at_the_given_name() {
    assert_eq!(place_field("self", "self.count"), Some("count"));
    assert_eq!(place_field("main", "main.a.b"), Some("a.b"));
    assert_eq!(place_field("main", "main.items[0]"), Some("items[0]"));
    assert_eq!(place_field("main", "main"), None);
    assert_eq!(place_field("main", "mainline.a"), None);
    assert_eq!(place_field("main", "other.count"), None);
    assert_eq!(place_field("main", ""), None);
    assert_eq!(place_field("main", "self.count"), None);
}

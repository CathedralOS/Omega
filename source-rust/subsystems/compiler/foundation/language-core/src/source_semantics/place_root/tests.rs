use super::{is_rooted_at, place_field, place_label};

#[test]
fn place_label_renders_the_member_path_below_the_root() {
    assert_eq!(place_label("self", "count"), "self.count");
    assert_eq!(place_label("main", "count"), "main.count");
    assert_eq!(place_label("main", "items[0]"), "main.items[0]");
    assert_eq!(place_label("holder", "a.b"), "holder.a.b");
}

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

#[test]
fn rootedness_covers_the_root_and_places_below_it() {
    assert!(is_rooted_at("main", "main"));
    assert!(is_rooted_at("main", "main.count"));
    assert!(!is_rooted_at("main", "mainline"));
    assert!(!is_rooted_at("main", "other.count"));
    assert!(is_rooted_at("self", "self.count"));
    assert!(!is_rooted_at("self", "main.count"));
}

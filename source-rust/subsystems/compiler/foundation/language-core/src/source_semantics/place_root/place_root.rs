pub const PLACE_MEMBER_SEPARATOR: char = '.';

pub fn place_label(root: &str, field: &str) -> String {
    let mut label = String::with_capacity(root.len() + 1 + field.len());
    label.push_str(root);
    label.push(PLACE_MEMBER_SEPARATOR);
    label.push_str(field);
    label
}

pub fn place_field<'label>(root: &str, label: &'label str) -> Option<&'label str> {
    label
        .strip_prefix(root)?
        .strip_prefix(PLACE_MEMBER_SEPARATOR)
}

pub fn is_rooted_at(root: &str, label: &str) -> bool {
    label == root || place_field(root, label).is_some()
}

#[cfg(test)]
mod tests;

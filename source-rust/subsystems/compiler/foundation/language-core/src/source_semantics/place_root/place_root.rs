// We define the `.` member separator and split rendered place labels
// (`root.field...`) by stripping both the root identifier and the separator,
// which prevents matching bare roots or longer identifiers that merely share a
// prefix (such as `main` against `mainline.a`).

pub const PLACE_MEMBER_SEPARATOR: char = '.';

pub fn place_field<'label>(root: &str, label: &'label str) -> Option<&'label str> {
    label
        .strip_prefix(root)?
        .strip_prefix(PLACE_MEMBER_SEPARATOR)
}

#[cfg(test)]
mod tests;

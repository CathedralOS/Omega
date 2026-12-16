pub const PLACE_MEMBER_SEPARATOR: char = '.';

pub fn place_field<'label>(root: &str, label: &'label str) -> Option<&'label str> {
    label
        .strip_prefix(root)?
        .strip_prefix(PLACE_MEMBER_SEPARATOR)
}

#[cfg(test)]
mod tests;

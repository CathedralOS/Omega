// Validates package-relative `.omg` logical filenames shared by import
// resolution and generated sources.

pub fn is_component(text: &str) -> bool {
    !text.is_empty()
        && text
            .chars()
            .all(|character| character.is_alphanumeric() || matches!(character, '_' | '-'))
}

// Splitting on `/` after stripping `.omg` rejects empty segments, leading or
// trailing slashes, backslashes, and `..` traversal components because `.` is
// excluded by `is_component`.
pub fn is_valid(text: &str) -> bool {
    text.strip_suffix(".omg")
        .is_some_and(|stem| stem.split('/').all(is_component))
}

pub fn is_component(text: &str) -> bool {
    !text.is_empty()
        && text
            .chars()
            .all(|character| character.is_alphanumeric() || matches!(character, '_' | '-'))
}

pub fn is_valid(text: &str) -> bool {
    text.strip_suffix(".omg")
        .is_some_and(|stem| stem.split('/').all(is_component))
}

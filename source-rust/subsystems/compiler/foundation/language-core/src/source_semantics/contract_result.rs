pub const RESERVED_RESULT: &str = "result";

pub fn is_reserved_result(name: &str) -> bool {
    name == RESERVED_RESULT
}

pub fn signature_reserves_result<'name>(
    mut parameter_names: impl Iterator<Item = &'name str>,
) -> bool {
    !parameter_names.any(is_reserved_result)
}

// Defines the reserved `result` postcondition binder spelling and checks
// whether a callable's parameter list leaves it free for contract clauses.

pub const RESERVED_RESULT: &str = "result";

pub fn is_reserved_result(name: &str) -> bool {
    name == RESERVED_RESULT
}

// A formal parameter named `result` shadows the implicit return-value binder
// in contract clauses, so the signature only reserves `result` when no
// parameter claims that name.
pub fn signature_reserves_result<'name>(
    mut parameter_names: impl Iterator<Item = &'name str>,
) -> bool {
    !parameter_names.any(is_reserved_result)
}

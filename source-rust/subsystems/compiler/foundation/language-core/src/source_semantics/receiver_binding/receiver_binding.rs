// We define the canonical `self` receiver keyword spelling and exact-match
// predicate shared by method resolution, typing, and diagnostics.

pub const SELF_RECEIVER: &str = "self";

pub fn is_self_receiver(name: &str) -> bool {
    name == SELF_RECEIVER
}

#[cfg(test)]
mod tests;

pub const SELF_RECEIVER: &str = "self";

pub fn is_self_receiver(name: &str) -> bool {
    name == SELF_RECEIVER
}

#[cfg(test)]
mod tests;

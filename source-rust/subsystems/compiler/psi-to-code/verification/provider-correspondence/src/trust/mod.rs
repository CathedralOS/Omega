// We match authored root grants to the exact provider plan or native binding
// selected for the current target. Each provider grant must resolve to a
// unique selected plan with the same package owner (unless the grant explicitly
// targets other hosts), and each boundary-requirement grant must resolve to a
// unique native binding with a completed Build occurrence for the checked
// contract.

// Implementation lives in `provider_grants.rs`; unit tests live in `tests.rs`.

#[cfg(test)]
mod tests;

mod provider_grants;
pub use provider_grants::selected_provider_grants;

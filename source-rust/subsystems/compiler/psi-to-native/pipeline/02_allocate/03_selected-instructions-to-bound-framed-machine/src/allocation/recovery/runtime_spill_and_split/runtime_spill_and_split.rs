/*
We implement the runtime register-pressure recovery rewrites replayed during
allocation: runtime constant/address rematerialization (`runtime_rematerialization`),
stack-slot spill store/reload insertion (`runtime_spill`), and live-range copy
splitting around fixed-register pins (`runtime_split`).
*/

#[cfg(test)]
mod matrix_tests;
#[cfg(test)]
mod tests;

pub(crate) mod cold_call_split;
pub(crate) mod runtime_rematerialization;

#[path = "runtime_spill/runtime_spill.rs"]
pub(crate) mod runtime_spill;

#[path = "runtime_split/runtime_split.rs"]
pub(crate) mod runtime_split;

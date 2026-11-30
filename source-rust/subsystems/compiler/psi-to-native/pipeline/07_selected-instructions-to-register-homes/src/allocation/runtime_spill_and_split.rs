/*
We implement the runtime register-pressure recovery rewrites replayed during
allocation: runtime constant/address rematerialization (`runtime_rematerialization`),
stack-slot spill store/reload insertion (`runtime_spill`), and live-range copy
splitting around fixed-register pins (`runtime_split`).
*/

#[cfg(test)]
mod tests;

pub(crate) mod runtime_rematerialization;

pub(crate) mod runtime_spill;

pub(crate) mod runtime_split;

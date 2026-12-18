// We organize callback and calling-ABI interface records into five submodules:
// `callback_declarations` (arena-backed rosters, contract envelopes, and
// resource fingerprints), `callback_application` (bound registrar slots),
// `calling_policies` (calling ABI keys, storage/telescope layouts, opaque
// representations, and policy requests), `installed_interrupt` (statically
// installed interrupt slots and their bound callbacks), and `result_regions`
// (lazy leaf-by-leaf borrow-region queries over boundary results).
//
// All records here remain target-neutral Psi contracts; lowering calling
// telescopes and interrupt thunks to machine code belongs in `psi-to-code`.

//! Callback declarations/applications, calling policies, installed interrupts, and result regions.

pub mod callback_application;
pub mod callback_declarations;
pub mod calling_policies;
pub mod installed_interrupt;
pub(crate) mod result_regions;

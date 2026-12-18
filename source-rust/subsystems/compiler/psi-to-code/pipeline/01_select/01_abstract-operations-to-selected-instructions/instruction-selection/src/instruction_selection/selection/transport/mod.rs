// We own the intra-function transport analyses and post-selection cleanup
// passes that sit around scalar and structural lowering. Before selection
// emits instructions, `block_order`, `value_transport`, `parameter_use`,
// `place_declaration`, and `foreign_scalar_backings` establish block order,
// live value demand, referent liveness, and backing homes. After selection,
// `shared_parameters`, `jump_contraction`, `shifted_alu_fusion`,
// `slp_vectorize`, and `view_descriptor_loads` collapse redundant stack-slot
// copies, contract jump chains and branches, fuse target patterns, pack
// contiguous scalar stores into 128-bit SIMD windows, and eliminate redundant
// view-descriptor reloads, local-slot loads/stores, and pure SSA expressions.
//
// Everything here stays strictly within one function's legalized or selected
// IR and preserves Stage 09 memory-access, boundary-settlement, and work
// provenance contracts. Cross-function ABI planning, register allocation, and
// machine encoding belong to downstream stages.

pub(crate) mod block_order;
pub(crate) mod foreign_scalar_backings;
pub(crate) mod jump_contraction;
pub(crate) mod parameter_use;
pub(crate) mod place_declaration;
pub(crate) mod shared_parameters;
pub(crate) mod shifted_alu_fusion;
pub(crate) mod slp_vectorize;
pub(crate) mod value_transport;
pub(crate) mod view_descriptor_loads;

//! Block order, value demand, parameter sharing, place declarations, and foreign backings.

pub(crate) mod auto_vectorize;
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

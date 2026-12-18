// Wire codecs for scalar-related `TerminalModule` sections: folded constants, scalar
// applications, scalar block invariants, range/completion conditions, and scalar predicates.
// `scalar_application_wire` nests `scalar_condition_wire` (which in turn nests
// `scalar_predicate_wire`) and `proof_scope_wire`; all five submodules are re-exported by
// `module_wire`.

pub(crate) mod folded_constant_wire;
pub(crate) mod scalar_application_wire;
pub(crate) mod scalar_block_invariant_wire;
pub(crate) mod scalar_condition_wire;
pub(crate) mod scalar_predicate_wire;

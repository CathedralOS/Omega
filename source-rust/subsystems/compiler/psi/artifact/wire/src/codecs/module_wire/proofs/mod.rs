// Wire codecs for proof-related `TerminalModule` sections: closed-conformance applications,
// proof-output calls, proof-application scopes, and theorem parameters/applications/citations.
// Each submodule maps its proof records onto `wire_fields` primitives and is re-exported by
// `module_wire`.

pub(crate) mod closed_conformance_wire;
pub(crate) mod proof_output_wire;
pub(crate) mod proof_scope_wire;
pub(crate) mod theorem_parameter_wire;

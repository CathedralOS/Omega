// Wire codecs for call-related `TerminalModule` sections: machine/boundary callables, callback
// and boundary applications, calling signatures and ABI policies, operation crash contracts,
// suspension call plans and loan graphs, and task-activation demands. Each submodule maps one
// call-surface record family onto `wire_fields` primitives and is re-exported by `module_wire`.

pub(crate) mod boundary_application_wire;
pub(crate) mod callable_wire;
pub(crate) mod callback_application_wire;
pub(crate) mod calling_signature_wire;
pub(crate) mod operation_crash_contract_wire;
pub(crate) mod suspension_wire;
pub(crate) mod task_activation_wire;

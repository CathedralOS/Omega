//! Language spellings, operation catalogs, atomic ordering laws and access contracts
//! shared by the source compiler, portable Psi and native code.

#![forbid(unsafe_code)]

pub mod atomic;
mod builtin_function;
pub use builtin_function::BuiltinFunction;
pub mod build_operations;
pub mod build_protocol;
pub mod bundled_files;
pub mod byte_predicates;
pub mod core_vocabulary;
pub mod float_operations;
#[path = "inline_assembly/inline_assembly.rs"]
pub mod inline_assembly;
pub mod sealed_intrinsics;
mod source_semantics;

pub use atomic::{AtomicOrderingPlan, MemoryOrdering};
pub use cast_form::CastForm;
pub use operator_spelling::OperatorSpelling;
pub use source_semantics::callable_contract::{
    CallableContractAxes, CrashAxis, CrashClauseBound, OpenContractAxis, ReachAxis,
};
pub use source_semantics::contract_result::{
    self, RESERVED_RESULT, is_reserved_result, signature_reserves_result,
};
pub use source_semantics::place_root::{
    self, PLACE_MEMBER_SEPARATOR, is_rooted_at, place_field, place_label,
};
pub use source_semantics::receiver_binding::{self, SELF_RECEIVER, is_self_receiver};
pub use source_semantics::{
    BindingRelevance, CallOperationalAcknowledgement, CallOperationalAcknowledgementOrigin,
    CarryAddress, CarryCpu, CarryHostThread, CarryPolicy, CarrySuspension, DataSupplyMode,
    DomainClassification, DomainPredicatePresence, LocalBindingRole, Multiplicity,
    OperationalModality, PatternComponent, PatternSelector, ReferenceAccess,
};

/// Imports and generated sources use the same package-relative filenames.
pub mod logical_filename;

pub mod cast_form;

pub mod data_layout_queries;

pub mod descriptor_tables;

pub mod layout_storage;

pub mod operator_spelling;

pub mod static_interrupts;

pub mod native_call;

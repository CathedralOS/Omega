// We hold the shared language vocabulary for the compiler: surface spellings,
// builtin and inline-assembly catalogs, atomic ordering laws, physical register
// and calling-convention tables, and source-semantics lattices. Every major
// stage—`source-to-psi`, portable Psi, and `psi-to-code`—imports these types so
// that names, wire tags, and contract rules have a single definition.

// Everything in this crate is pure data and pure predicates under
// `#![forbid(unsafe_code)]`; there are no arenas, AST nodes, or stage IR types.
// Anything that needs symbol tables, type environments, or target code
// emission belongs in the owning compiler stage rather than here.

#![forbid(unsafe_code)]
#![deny(clippy::wildcard_enum_match_arm)]

#[path = "atomic/atomic.rs"]
pub mod atomic;
mod product_path;
pub use atomic::{AtomicOrderingPlan, MemoryOrdering};
pub use product_path::{RequirementName, SourceLocator};

#[path = "build/operations.rs"]
pub mod build_operations;
#[path = "build/protocol.rs"]
pub mod build_protocol;

#[path = "catalogs/builtin_function.rs"]
mod builtin_function;
#[path = "catalogs/bundled_files.rs"]
pub mod bundled_files;
#[path = "catalogs/byte_predicates.rs"]
pub mod byte_predicates;
#[path = "catalogs/core_vocabulary/core_vocabulary.rs"]
pub mod core_vocabulary;
#[path = "catalogs/cpu_features/cpu_features.rs"]
pub mod cpu_features;
#[path = "catalogs/float_operations/float_operations.rs"]
pub mod float_operations;
#[path = "catalogs/sealed_intrinsics/sealed_intrinsics.rs"]
pub mod sealed_intrinsics;
pub use builtin_function::BuiltinFunction;

#[path = "layout/data_layout_queries.rs"]
pub mod data_layout_queries;
#[path = "layout/layout_storage.rs"]
pub mod layout_storage;

#[path = "native/descriptor_tables.rs"]
pub mod descriptor_tables;
#[path = "inline_assembly/inline_assembly.rs"]
pub mod inline_assembly;
#[path = "native/native_call.rs"]
pub mod native_call;
#[path = "native/static_interrupts.rs"]
pub mod static_interrupts;

/// Imports and generated sources use the same package-relative filenames.
#[path = "source_semantics/logical_filename.rs"]
pub mod logical_filename;

#[path = "source_semantics/cast_form.rs"]
pub mod cast_form;
#[path = "source_semantics/operator_spelling.rs"]
pub mod operator_spelling;
#[path = "source_semantics/source_semantics.rs"]
mod source_semantics;
pub use cast_form::CastForm;
pub use operator_spelling::OperatorSpelling;
pub use source_semantics::callable_contract::{
    CallableContractAxes, CrashAxis, CrashClauseBound, OpenContractAxis, ReachAxis,
};
pub use source_semantics::contract_result::{
    self, RESERVED_RESULT, is_reserved_result, signature_reserves_result,
};
pub use source_semantics::place_root::{self, PLACE_MEMBER_SEPARATOR, place_field};
pub use source_semantics::receiver_binding::{self, SELF_RECEIVER, is_self_receiver};
pub use source_semantics::{
    BindingRelevance, CallOperationalAcknowledgement, CallOperationalAcknowledgementOrigin,
    CarryAddress, CarryCpu, CarryHostThread, CarryPolicy, CarrySuspension, DataSupplyMode,
    DomainClassification, DomainPredicatePresence, LocalBindingRole, Multiplicity,
    OperationalModality, PatternComponent, PatternSelector, ReferenceAccess,
};

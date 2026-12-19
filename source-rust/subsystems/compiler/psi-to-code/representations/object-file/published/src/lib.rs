#![deny(clippy::wildcard_enum_match_arm)]
// Published object representations crossing the boundary from stage 14
// (`object-file`) to stage 15 (`image-emission` and `native-artifact`).
//
// Stage 14 assembles linkable body sections (`sections`), entry/bridge/adapter
// objects (`entries`), placed foreign-call custody records (`foreign_calls`),
// and optional audit-replay containers (`publication`). Every issued wrapper
// requires an `issuer::ObjectPublisher` token at construction so stage 15 can
// trust that object-relative offsets, relocations, and body evidence were
// produced together rather than pieced together downstream.
//
// Scope boundary: this crate owns the issued data structures and foreign-call
// span placement checks only. All offsets stored here remain object-relative;
// rebasing them into final image addresses belongs to stage 15.

//! Linkable body objects, entry/bridge objects, and optional replay containers
//! issued by stage 14 (`object-file`) and consumed by stage 15 (`image-emission`
//! and `native-artifact`).
//!
//! Only stage 14 holds `crate::issuer::ObjectPublisher`, so downstream
//! crates cannot forge an issued object:
//!
//! ```compile_fail,E0308
//! fn forge_object(
//!     publication: published_object::ObjectPublication,
//!     sections: std::sync::Arc<published_object::FunctionObjectSections>,
//! ) {
//!     let _ = published_object::PublishedFunctionObject::issue((), publication, sections, None);
//! }
//! ```
//!
//! ```compile_fail,E0308
//! fn forge_private_entry(
//!     identity: function_identity::MachineFunctionIdentity,
//!     transport: published_object::CallableEntryTransport,
//! ) {
//!     let _ = published_object::PrivateEntryObject::issue((), identity, transport);
//! }
//! ```
#![forbid(unsafe_code)]

#[path = "../../../machine-code/placed/src/lib.rs"]
pub mod placed_body;

#[path = "../issuer/src/lib.rs"]
pub mod issuer;

pub mod entries;
pub mod foreign_calls;
pub mod publication;
pub mod sections;

pub use entries::{
    BridgeCallRelocation, CallableEntryTransport, ForeignAdapterObject, ForeignAdapterObjectParts,
    HostedProgramObject, NativeBridgeObject, NativeEntryBridge, NativeForeignBridge,
    PhysicalProgramObject, PrivateEntryObject,
};
pub use foreign_calls::{
    ForeignCallPlacementError, ObjectForeignCall, derive_normalized_foreign_call_custody,
    place_foreign_call,
};
pub use publication::{
    BodyPublication, ObjectPublication, PlacedFunctionText, PublishedFunctionObject,
    RelocationFreeObjectContainerError, StagedOptimizedRelocationFreeObjectContainer,
};
pub use sections::{
    BYTE_LITERAL_POOL_SYMBOL_NAME, BodyObjectError, CodeDescriptorSource, FunctionObjectSections,
    NativeCodeLayoutPool, NativeLayoutObject, ObjectByteLiteralAddress, ObjectByteLiteralPool,
    ObjectCodeDescriptor, ObjectCodeDescriptorPool, ObjectFunctionLocation,
    RETAINED_ENTRY_STORAGE_SYMBOL_NAME, code_descriptor_address_source,
    code_descriptor_target_entries, declare_image_residence_symbol,
};

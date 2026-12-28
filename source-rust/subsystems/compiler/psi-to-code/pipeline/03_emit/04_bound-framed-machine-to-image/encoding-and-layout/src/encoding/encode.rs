// We expose stage 11's single public entry point (`encode`), dispatching any
// sealed `BoundForm` issued by stage 09's installation binding—either a
// `BoundFunctionBody` or one of the bound entry recipes—into its
// layout-independent `encoded_body` representation. Sealing `BoundForm` behind
// `sealed::BoundFormSealed` ensures callers outside this crate cannot bypass
// installation binding or forge bound recipes.
//
// We intentionally stop at layout-independent machine bytes: inter-block branch
// displacements stay in `DeferredControl` templates, and inter-function calls,
// foreign imports, and image addresses stay as symbolic fixups for layout and
// text placement.

//! Encode the complete framed physical program and its bound entry recipes
//! before layout.
//!
//! [`encode`] is the single entry point for stage 11. It accepts any sealed
//! [`BoundForm`] issued by stage 09's installation binding — either a
//! [`bound_framed_machine::BoundFunctionBody`] or one of the bound entry
//! recipes under [`bound_framed_machine::entries`] — and returns the
//! corresponding representation issued by [`encoded_body`].
//!
//! Module layout:
//! - [`body`]: function-body frame protocol, control, and row encoding.
//! - [`entries`]: adapter, callable, hosted, physical, import, and fixed-activation encoding.
//!
//! Only a body or entry with bound installation resources can reach encoding:
//! ```compile_fail,E0277
//! fn skip_binding(body: entry_planning::PreparedFunctionBody) {
//!     let _ = selected_form_encoding_to_resolved_layout::encoding::encode(body);
//! }
//! ```
//! ```compile_fail,E0277
//! fn skip_adapter_binding(
//!     plan: physical_recipes::native_foreign_bridge::ForeignAdapterPlan<
//!         entry_planning::PhysicalRecipeOrigin,
//!     >,
//! ) {
//!     let _ = selected_form_encoding_to_resolved_layout::encoding::encode(plan);
//! }
//! ```
//! Only stage 09's installation binding imports the issuer:
//! ```compile_fail,E0432
//! use installation_binding_issuer::BINDER;
//! ```
//! The encoder cannot issue a bound body or bound entry from its own recipes:
//! ```compile_fail,E0308
//! fn forge<F, I, A, P>(
//!     plan: physical_recipes::frame_protocol::PlannedFunctionBody<F, I>,
//!     installations: std::sync::Arc<A>,
//!     requirements: machine_code::layout::BoundEncodingRequirements<P>,
//! ) {
//!     let _ = bound_framed_machine::BoundFunctionBody::from_binding(
//!         (),
//!         plan,
//!         installations,
//!         Vec::new(),
//!         requirements,
//!     );
//! }
//! ```
//! ```compile_fail,E0308
//! let _ = bound_framed_machine::entries::BoundEntry::from_binding((), ());
//! ```
//! An independent flag cannot change which originals this body retains:
//! ```compile_fail,E0061
//! fn change_request<F, I, A, P>(
//!     body: bound_framed_machine::BoundFunctionBody<F, I, A, P>,
//! ) {
//!     let _ = selected_form_encoding_to_resolved_layout::encoding::encode(body, true);
//! }
//! ```
//! The encoder carries any publication issued by binding without inspecting it:
//! ```compile_fail,E0616
//! fn inspect_publication<F, I, A, P>(
//!     body: bound_framed_machine::BoundFunctionBody<F, I, A, P>,
//! ) {
//!     let (_, _, binding) = body.into_encoding_parts();
//!     let _ = binding.publication;
//! }
//! ```
//! Internal entry and adapter encoders are not part of stage 11's public surface:
//! ```compile_fail,E0432
//! use selected_form_encoding_to_resolved_layout::encoding::hosted_entry::encode_hosted_entry;
//! ```
//! ```compile_fail,E0432
//! use selected_form_encoding_to_resolved_layout::encoding::callable_entry::encode_private_function_entry;
//! ```

#[path = "body/body.rs"]
pub(crate) mod body;
#[path = "entries/entries.rs"]
pub(crate) mod entries;

#[cfg(feature = "test-support")]
pub mod test_support;

pub use body::FunctionBodyEncodingError;

mod sealed {
    pub trait BoundFormSealed {
        type Encoded;
        type Error;
        fn encode_bound(self) -> Result<Self::Encoded, Self::Error>;
    }
}

/// A bound framed body or entry recipe issued by stage 09's installation binding
/// that stage 11 encodes into an [`encoded_body`] representation.
pub trait BoundForm: sealed::BoundFormSealed {}

/// Encode one bound function body or bound entry recipe into its layout-independent
/// selected-form representation.
pub fn encode<T: BoundForm>(input: T) -> Result<T::Encoded, T::Error> {
    input.encode_bound()
}

//! Typed declarations, their visibility and their selected implementations.

pub(crate) mod build_selections;
pub mod compiler_intrinsics;
pub(crate) mod declaration_reflection;
pub mod declarations;
#[path = "declared_bindings/declared_bindings.rs"]
pub(crate) mod declared_bindings;
#[path = "native_locators/native_locators.rs"]
pub mod native_locators;
pub(crate) mod numeric_declarations;
pub(crate) mod operator_declarations;
#[path = "product_operand/product_operand.rs"]
pub mod product_operand;
#[path = "service_declarations/service_declarations.rs"]
pub mod service_declarations;
pub mod source_names;
pub mod source_subjects;
#[path = "trait_definition/trait_definition.rs"]
pub mod trait_definition;

/*
We represent typed declaration records (`declarations`), including domains, data
definitions, constants, measures, wire schemas, layout storage, visibility,
numeric/float intrinsics, and boundary completions in `TypedTrees`.
*/

pub mod boundary_completions;

pub mod calling_vocabulary;
pub mod constant;
pub mod data;
pub mod domain;
pub mod intrinsic_requirements;
pub mod invocations;
pub mod layout_storage;
pub mod measure;
pub mod numeric_intrinsics;
pub use crate::definitions::{product_operand, trait_definition};
pub use crate::source_state::operator_declarations::operator;
pub mod visibility;
pub mod wire;

pub mod type_aliases;

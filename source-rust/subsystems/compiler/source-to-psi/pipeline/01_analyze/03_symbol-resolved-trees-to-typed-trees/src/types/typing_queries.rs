/*
These queries read retained declaration identities and already formed types.
They establish no contract, value inhabitation, or body judgment. A missing
required type is unavailable rather than reconstructed with the retired checker.
*/

mod expression_types;
mod fields;
mod literals;
mod projections;
#[cfg(test)]
mod tests;
mod unbound_calls;

pub(crate) use expression_types::{DeclaredExpressionTypes, declared_expression_type};
pub(crate) use fields::{
    call_target_parameters, collection_element_type, collection_field_type, exact_declared_field,
    float_literal_atom, selected_construction_field_type, selected_member_value_type,
};
pub(crate) use literals::{land_owned_fixed_byte_literal, scoped_expression_type_reference};
pub(crate) use projections::{
    declared_callable_value_type, declared_field_type, declared_place_type,
    declared_projection_field,
};
#[cfg(test)]
pub(crate) use unbound_calls::defer_unbound_calls;
pub(crate) use unbound_calls::defer_unbound_calls_in_cohort;

use fields::projected_field_owner;
use literals::{CallReceiver, static_namespace};
#[cfg(test)]
use unbound_calls::{DeclaredCallTargets, complete_byte_domain_selection};

use crate::source_state::{
    TypedTrees,
    data::DataField,
    deferred_refusals::DeferredRequest,
    expression::{
        CollectionMeasure, ExpressionHandle, ExpressionNode, MemberSelection, TableNamePath,
        TableStructLiteral, UnaryOperator,
    },
    signature::StateParameter,
    types::{PrimitiveType, TypeReferenceHandle, TypeReferenceNode},
};
use diagnostics::Diagnostic;
use numeric_literals::FloatFormat;
use numerics::arithmetic::ArithmeticDomain;
use symbols::{BuiltinTypeAtom, SymbolHandle, SymbolKind};

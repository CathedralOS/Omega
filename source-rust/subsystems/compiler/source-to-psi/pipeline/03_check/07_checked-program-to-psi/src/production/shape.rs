// Validates and extracts flat record result shapes for Build declaration-description queries in the `production` module.

use std::sync::Arc;

use diagnostics::{Diagnostic, PublicationRefusalKind};
use semantic_vocabulary::StructuralTypeId;
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, StructuralFieldType, StructuralTypeShape,
    TerminalModule,
};

use crate::{TerminalBuildValueField, TerminalBuildValueShape as Shape};

fn refused(detail: &'static str) -> Vec<Diagnostic> {
    vec![Diagnostic::error(detail).with_refusal_kind(PublicationRefusalKind::BuildCompanionRefused)]
}

fn storage(
    module: &TerminalModule,
    id: StructuralTypeId,
) -> Result<&StructuralTypeShape, Vec<Diagnostic>> {
    let declaration = module
        .structural_type(id)
        .ok_or_else(|| refused("Build description lost its storage declaration"))?;
    // Description query results are materialized directly by the Build host as
    // plain data; linear claims, quotient storage, and scalar restrictions have
    // no host-side representation and must be refused here.
    if declaration.owns_linear_claim
        || declaration.quotient_carrier.is_some()
        || declaration.scalar_restriction.is_some()
    {
        return Err(refused("Build description needs plain storage"));
    }
    Ok(&declaration.shape)
}

pub(super) fn declaration_query_shape(
    module: &TerminalModule,
    boundary: &BoundaryMachineDeclaration,
) -> Result<Arc<Shape>, Vec<Diagnostic>> {
    if !boundary.parameter_order.is_empty()
        || !boundary.scalar_parameters.is_empty()
        || !boundary.structural_parameters.is_empty()
    {
        return Err(refused("a declaration query has ordinary operands"));
    }
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err(refused("a declaration query has no structural result"));
    };
    let StructuralTypeShape::Record { fields, .. } = storage(module, result.structural_type)?
    else {
        return Err(refused("a declaration query must return a record"));
    };
    let mut retained = Vec::with_capacity(fields.len());
    for field in fields {
        if field.relevance.is_erased() {
            return Err(refused("a Build description contains an erased field"));
        }
        let name = module
            .identities
            .text(field.identity)
            .filter(|name| !name.is_empty())
            .ok_or_else(|| refused("a Build description field has no label"))?;
        let shape = match &field.field_type {
            StructuralFieldType::Scalar(scalar) => Shape::Scalar(*scalar),
            StructuralFieldType::ByteSequence(view) if view.is_shared_readable_view() => {
                Shape::Bytes
            }
            StructuralFieldType::Structural(child) => match storage(module, *child)? {
                StructuralTypeShape::PrimitiveScalar(scalar) => Shape::Scalar(*scalar),
                StructuralTypeShape::ByteSequence(view) if view.is_shared_readable_view() => {
                    Shape::Bytes
                }
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::ElementView { .. }
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::FixedArray { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => {
                    return Err(refused("unsupported Build description field storage"));
                }
            },
            StructuralFieldType::Atomic(_)
            | StructuralFieldType::AtomicBoundedInteger(_)
            | StructuralFieldType::BoundedInteger(_)
            | StructuralFieldType::RefinedScalar(_)
            | StructuralFieldType::IeeeFloat(_)
            | StructuralFieldType::ByteSequence(_)
            | StructuralFieldType::PredicateByteSequence { .. }
            | StructuralFieldType::Erased { .. } => {
                return Err(refused("unsupported Build description field storage"));
            }
        };
        retained.push(TerminalBuildValueField {
            id: field.id,
            name: name.to_owned(),
            shape: Arc::new(shape),
        });
    }
    Ok(Arc::new(Shape::Record { fields: retained }))
}

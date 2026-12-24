// Recovers owned `TerminalBuildValueShape` carriers from a published `TerminalModule` for the `build` module, visiting each structural type once and refusing cycles.
use crate::{TerminalBuildValueCase, TerminalBuildValueField, TerminalBuildValueShape};
use diagnostics::Diagnostic;
use semantic_vocabulary::StructuralTypeId;
use std::sync::Arc;
use terminal_psi::{StructuralFieldType, StructuralTypeShape, TerminalModule};

fn refused(detail: &str) -> Diagnostic {
    Diagnostic::error(detail)
        .with_refusal_kind(diagnostics::PublicationRefusalKind::BuildCompanionRefused)
}
enum LocatorShapeState {
    Unread,
    Active, // Currently on the recursion stack; hitting it again means a cyclic owned shape.
    Ready(Arc<TerminalBuildValueShape>),
}

pub(crate) struct NativeLocatorShapes {
    rows: Vec<(StructuralTypeId, LocatorShapeState)>, // Sorted by `StructuralTypeId`, strictly unique.
}
impl NativeLocatorShapes {
    pub(crate) fn new(module: &TerminalModule) -> Result<Self, Diagnostic> {
        let mut rows = module
            .types
            .structural_types
            .iter()
            .map(|row| (row.id, LocatorShapeState::Unread))
            .collect::<Vec<_>>();
        if rows.len() > 1 {
            if !rows.is_sorted_by_key(|(id, _)| *id) {
                rows.sort_unstable_by_key(|(id, _)| *id);
            }
            if rows.windows(2).any(|pair| pair[0].0 == pair[1].0) {
                return Err(refused("native locator type rows repeat an identity"));
            }
        }
        Ok(Self { rows })
    }

    fn position_of(&self, id: StructuralTypeId) -> Option<usize> {
        // Structural type IDs are usually 1-based and dense, so probe `id - 1`
        // directly in O(1) before falling back to binary search for sparse tables.
        if let Some(slot) = usize::try_from(id.get())
            .ok()
            .and_then(|value| value.checked_sub(1))
            && self.rows.get(slot).is_some_and(|(row_id, _)| *row_id == id)
        {
            return Some(slot);
        }
        self.rows
            .binary_search_by_key(&id, |(row_id, _)| *row_id)
            .ok()
    }
}

pub(crate) fn collect_shape(
    module: &TerminalModule,
    id: StructuralTypeId,
    shapes: &mut NativeLocatorShapes,
) -> Result<Arc<TerminalBuildValueShape>, Diagnostic> {
    let position = shapes
        .position_of(id)
        .ok_or_else(|| refused("native locator child has no declaration"))?;
    match &shapes.rows[position].1 {
        LocatorShapeState::Ready(shape) => return Ok(Arc::clone(shape)),
        LocatorShapeState::Active => {
            return Err(refused("native locator has a recursive owned shape"));
        }
        LocatorShapeState::Unread => {}
    }
    shapes.rows[position].1 = LocatorShapeState::Active;
    let invalid_locator = |detail: &'static str| {
        Diagnostic::error(detail)
            .with_refusal_kind(diagnostics::PublicationRefusalKind::InvalidNativeLocator)
    };
    let row = module
        .structural_type(id)
        .ok_or_else(|| invalid_locator("native locator child has no declaration"))?;
    // Native locators cross the Build host boundary as plain owned data;
    // linear claims and quotient carriers cannot be materialized by the host.
    if row.owns_linear_claim || row.quotient_carrier.is_some() {
        return Err(invalid_locator(
            "native locator cannot retain linear claims or quotient storage",
        ));
    }
    let shape = match &row.shape {
        StructuralTypeShape::PrimitiveScalar(scalar) => TerminalBuildValueShape::Scalar(*scalar),
        StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => {
            TerminalBuildValueShape::Bytes
        }
        StructuralTypeShape::Record { fields, .. } => {
            let mut retained = Vec::with_capacity(fields.len());
            for field in fields {
                if field.relevance.is_erased() {
                    return Err(refused("a Build record contains an erased field"));
                }
                let shape = match field.field_type {
                    StructuralFieldType::Scalar(scalar) => {
                        Arc::new(TerminalBuildValueShape::Scalar(scalar))
                    }
                    StructuralFieldType::Structural(child) => collect_shape(module, child, shapes)?,
                    StructuralFieldType::ByteSequence(carrier)
                        if carrier.is_shared_readable_view() =>
                    {
                        Arc::new(TerminalBuildValueShape::Bytes)
                    }
                    StructuralFieldType::Atomic(_)
                    | StructuralFieldType::AtomicBoundedInteger(_)
                    | StructuralFieldType::BoundedInteger(_)
                    | StructuralFieldType::RefinedScalar(_)
                    | StructuralFieldType::IeeeFloat(_)
                    | StructuralFieldType::ByteSequence(_)
                    | StructuralFieldType::PredicateByteSequence { .. }
                    | StructuralFieldType::Erased { .. } => {
                        return Err(refused("a Build record has unsupported field storage"));
                    }
                };
                retained.push(TerminalBuildValueField {
                    id: field.id,
                    name: Arc::from(label(module, field.identity)?),
                    shape,
                });
            }
            TerminalBuildValueShape::Record { fields: retained }
        }
        StructuralTypeShape::FixedArray { element, length } => TerminalBuildValueShape::Array {
            length: length.literal().ok_or_else(|| {
                invalid_locator("native locator requires a closed array extent")
            })?,
            element: collect_shape(module, *element, shapes)?,
        },
        StructuralTypeShape::Sum { cases } => TerminalBuildValueShape::Sum {
            cases: cases
                .iter()
                .map(|case| {
                    Ok(TerminalBuildValueCase {
                        id: case.id,
                        name: Arc::from(label(module, case.identity)?),
                        fields: case
                            .fields
                            .iter()
                            .map(|field| {
                                if field.relevance.is_erased() {
                                    return Err(invalid_locator(
                                        "native locator cannot consume erased fields",
                                    ));
                                }
                                let shape = match field.field_type {
                                    StructuralFieldType::Scalar(scalar) => {
                                        Arc::new(TerminalBuildValueShape::Scalar(scalar))
                                    }
                                    StructuralFieldType::Structural(child) => {
                                        collect_shape(module, child, shapes)?
                                    }
                                    StructuralFieldType::Atomic(_)
                                    | StructuralFieldType::AtomicBoundedInteger(_)
                                    | StructuralFieldType::BoundedInteger(_)
                                    | StructuralFieldType::RefinedScalar(_)
                                    | StructuralFieldType::IeeeFloat(_)
                                    | StructuralFieldType::ByteSequence(_)
                                    | StructuralFieldType::PredicateByteSequence { .. }
                                    | StructuralFieldType::Erased { .. } => {
                                        return Err(invalid_locator(
                                            "native locator field is not an owned scalar or structural value",
                                        ));
                                    }
                                };
                                Ok(TerminalBuildValueField {
                                    id: field.id,
                                    name: Arc::from(label(module, field.identity)?),
                                    shape,
                                })
                            })
                            .collect::<Result<_, Diagnostic>>()?,
                    })
                })
                .collect::<Result<_, Diagnostic>>()?,
        },
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => {
            return Err(invalid_locator(
                "native locator cannot retain references, views or opaque storage",
            ));
        }
    };
    let shape = Arc::new(shape);
    shapes.rows[position].1 = LocatorShapeState::Ready(Arc::clone(&shape));
    Ok(shape)
}
fn label(
    module: &TerminalModule,
    identity: terminal_psi::TerminalIdentityIndex,
) -> Result<&str, Diagnostic> {
    module.identities.text(identity).ok_or_else(|| {
        Diagnostic::error("native locator descriptor label is absent")
            .with_refusal_kind(diagnostics::PublicationRefusalKind::InvalidNativeLocator)
    })
}

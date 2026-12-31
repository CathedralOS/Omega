// Validates `EstablishZeroedStructural` rows and flattens their zeroed leaves
// into concrete `(byte_offset, byte_width)` store pairs.

use crate::instruction_selection::structural_inputs::structural_reference_input::{
    case_layout, primitive_geometry, projected_byte_field, runtime_projection, scalar_shape,
};
use calling_conventions::ValueShape;
use legalized_operations::LegalizedScalarInstructionKind;
use semantic_vocabulary::{
    IntegerSign, IntegerType, ScalarType, StructuralCaseId, StructuralFieldId,
};
use terminal_psi::{StructuralOperationResult, StructuralPathSegment, StructuralTypeDeclaration};

pub(crate) fn home<'a>(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    kind: Option<&'a legalized_operations::LegalizedScalarInstructionKind>,
    scalar_result: Option<legalized_operations::LegalizedValueDefinition>,
) -> Option<(&'a StructuralOperationResult, ValueShape)> {
    let LegalizedScalarInstructionKind::EstablishZeroedStructural { result, shape } = kind? else {
        return None;
    };
    let declarations = source.geometry();
    if scalar_result.is_some()
        || !matches!(
            result.multiplicity,
            terminal_psi::nonlinear_multiplicity_pair_pattern!()
        )
        || !result.claims.is_empty()
        || crate::instruction_selection::structural_inputs::shape(
            result.structural_type,
            declarations,
        )? != *shape
        || !terminal_semantics::zeroed_structural_shape(declarations.iter(), result.structural_type)
    {
        return None;
    }
    Some((result, *shape))
}

pub(crate) fn storage(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    result: &StructuralOperationResult,
) -> Option<Vec<(u32, u8)>> {
    let declarations = source.geometry();
    let leaves =
        terminal_semantics::zeroed_structural_leaves(declarations.iter(), result.structural_type)?;
    let mut stores = Vec::with_capacity(leaves.len());
    for leaf in leaves {
        let (offset, width, elements) = match &leaf {
            terminal_semantics::ZeroedStructuralLeaf::RecordField {
                path,
                field,
                scalar_type,
            } => {
                crate::instruction_selection::structural_inputs::structural_reference_input::store(
                    result.structural_type,
                    path,
                    *field,
                    *scalar_type,
                    declarations,
                )?
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyView {
                path,
                field: Some(field),
                carrier,
            } if carrier.byte_sequence_carrier().is_some() => {
                let geometry =
                    projected_byte_field(result.structural_type, path, *field, declarations)?;
                if !geometry.pointer_slots.is_empty() || !geometry.elements.is_empty() {
                    return None;
                }
                if let Some(pointer) = geometry.descriptor_offset {
                    stores.push((pointer, 8));
                }
                (geometry.length_offset, 8, geometry.elements)
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyView {
                path,
                field: None,
                carrier: terminal_psi::StructuralFieldType::Structural(carrier),
            } => {
                let (projected, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                if projected != *carrier || !elements.is_empty() {
                    return None;
                }
                let root_shape = crate::instruction_selection::structural_inputs::shape(
                    result.structural_type,
                    declarations,
                )?;
                let carrier_declaration = declarations.declaration(projected).ok()?;
                match carrier_declaration.shape {
                    terminal_psi::StructuralTypeShape::ElementView { access: None, .. } => {
                        let owned = declarations.owned_sequence(projected).ok()?;
                        let length_word =
                            calling_conventions::terminal_layout::element_view_length_offset(
                                &carrier_declaration.shape,
                            )?;
                        if owned.elements_offset < 8
                            || length_word != 0
                            || u64::from(base).checked_add(u64::from(owned.shape.byte_size))?
                                > u64::from(root_shape.byte_size)
                        {
                            return None;
                        }
                        (base.checked_add(length_word)?, 8, elements)
                    }
                    terminal_psi::StructuralTypeShape::ElementView {
                        access: Some(terminal_psi::StructuralAccess::SharedBorrow),
                        ..
                    } => {
                        let view_shape = crate::instruction_selection::structural_inputs::shape(
                            projected,
                            declarations,
                        )?;
                        let length_word =
                            calling_conventions::terminal_layout::element_view_length_offset(
                                &carrier_declaration.shape,
                            )?;
                        if view_shape != ValueShape::integer(16, 8)
                            || length_word != 8
                            || u64::from(base).checked_add(16)? > u64::from(root_shape.byte_size)
                        {
                            return None;
                        }
                        stores.push((base, 8));
                        (base.checked_add(length_word)?, 8, elements)
                    }
                    terminal_psi::StructuralTypeShape::ElementView {
                        access:
                            Some(
                                terminal_psi::StructuralAccess::Owned
                                | terminal_psi::StructuralAccess::MutableBorrow
                                | terminal_psi::StructuralAccess::WriteOnlyBorrow,
                            ),
                        ..
                    }
                    | terminal_psi::StructuralTypeShape::Opaque
                    | terminal_psi::StructuralTypeShape::BorrowingOpaque { .. }
                    | terminal_psi::StructuralTypeShape::Reference { .. }
                    | terminal_psi::StructuralTypeShape::PrimitiveScalar(_)
                    | terminal_psi::StructuralTypeShape::ByteSequence(_)
                    | terminal_psi::StructuralTypeShape::Record { .. }
                    | terminal_psi::StructuralTypeShape::FixedArray { .. }
                    | terminal_psi::StructuralTypeShape::Sum { .. }
                    | terminal_psi::StructuralTypeShape::Mixed { .. }
                    | terminal_psi::StructuralTypeShape::TargetSum { .. }
                    | terminal_psi::StructuralTypeShape::AtomicCell(_)
                    | terminal_psi::StructuralTypeShape::TypeParameter => return None,
                }
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyView { .. } => return None,
            terminal_semantics::ZeroedStructuralLeaf::CaseField {
                path,
                case,
                field,
                scalar_type,
            } => {
                let (carrier, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                let carrier_declaration = declarations.declaration(carrier).ok()?;
                let (field_offset, field_width) = case_payload_geometry(
                    carrier_declaration,
                    *case,
                    *field,
                    *scalar_type,
                    declarations,
                )?;
                (
                    base.checked_add(field_offset)?,
                    u32::from(field_width),
                    elements,
                )
            }
            terminal_semantics::ZeroedStructuralLeaf::ArrayScalar { path, scalar_type } => {
                primitive_geometry(result.structural_type, path, *scalar_type, declarations)?
            }
            terminal_semantics::ZeroedStructuralLeaf::EmptyScalarArray { .. } => {
                continue;
            }
            terminal_semantics::ZeroedStructuralLeaf::ByteArray { path, length } => {
                if *length == 0 {
                    continue;
                }
                let byte = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).ok()?);
                stores.reserve(usize::try_from(*length).ok()?);
                let mut element = Vec::with_capacity(path.len() + 1);
                element.extend_from_slice(path);
                element.push(StructuralPathSegment::FixedIndex(0));
                let last_slot = element.len() - 1;
                for index in (0..*length).rev() {
                    element[last_slot] = StructuralPathSegment::FixedIndex(index);
                    let (offset, width, elements) =
                        primitive_geometry(result.structural_type, &element, byte, declarations)?;
                    if !elements.is_empty() {
                        return None;
                    }
                    stores.push((offset, u8::try_from(width).ok()?));
                }
                continue;
            }
            terminal_semantics::ZeroedStructuralLeaf::SumSelection {
                path,
                structural_type,
                case,
                scalar_type,
            } => {
                let (carrier, base, elements) =
                    runtime_projection(result.structural_type, path, declarations)?;
                if carrier != *structural_type {
                    return None;
                }
                let carrier_declaration = declarations.declaration(carrier).ok()?;
                let (zero, tag_type) = carrier_declaration.shape.zero_case()?;
                if zero.id != *case || tag_type != *scalar_type || !elements.is_empty() {
                    return None;
                }
                let layout = case_layout(carrier, declarations)?;
                let ordinal = terminal_psi::structural_case_position(
                    carrier_declaration.shape.sum_cases()?,
                    *case,
                )?;
                if layout.case_selector(ordinal)? != 0 {
                    return None;
                }
                let offset = base.checked_add(layout.tag_byte_offset)?;
                for (start, width) in crate::instruction_selection::selection::construction::scalar_graph::structural::aggregates::tag_storage::chunks(layout.tag_shape.byte_size).ok()? {
                    stores.push((offset.checked_add(start)?, u8::try_from(width).ok()?));
                }
                continue;
            }
        };
        if !elements.is_empty() {
            return None;
        }
        stores.push((offset, u8::try_from(width).ok()?));
    }
    Some(stores)
}

fn case_payload_geometry(
    carrier: &StructuralTypeDeclaration,
    case: StructuralCaseId,
    field: StructuralFieldId,
    scalar_type: ScalarType,
    declarations: &crate::instruction_selection::native_geometry::NativeGeometry<'_>,
) -> Option<(u32, u8)> {
    let cases = carrier.shape.sum_cases()?;
    let ordinal = terminal_psi::structural_case_position(cases, case)?;
    let layout = case_layout(carrier.id, declarations)?;
    // Zero-filling a sum only selects this case when its physical tag selector
    // is zero.
    if layout.case_selector(ordinal)? != 0 {
        return None;
    }
    let (position, declaration) = cases
        .get(ordinal)?
        .fields
        .iter()
        .filter(|candidate| !candidate.relevance.is_erased())
        .enumerate()
        .find(|(_, candidate)| candidate.id == field)?;
    if declaration.field_type.scalar_type() != Some(scalar_type) {
        return None;
    }
    let packed = *layout.cases.get(ordinal)?.fields.get(position)?;
    let shape = scalar_shape(scalar_type)?;
    if packed.shape != shape {
        return None;
    }
    Some((packed.byte_offset, u8::try_from(shape.byte_size).ok()?))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::OpenBlock;
    use crate::instruction_selection::selection::scalar_graph::EmissionRow;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use crate::instruction_selection::selection::structural::aggregates::zeroed;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarInstruction, LegalizedScalarInstructionKind, LegalizedScalarReturn,
        LegalizedScalarReturnValue, LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{SelectedBlockId, SelectedBlockOrigin, SelectedInstructionKind};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, PlaceId, StructuralTypeId};
    use target::NativeTarget;
    use terminal_psi::{
        ArrayExtent, BindingRelevance, StructuralAccess, StructuralCaseDeclaration,
        StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn plain_declaration(
        id: StructuralTypeId,
        identity: terminal_psi::TerminalIdentityIndex,
        shape: StructuralTypeShape,
    ) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id,
            identity,
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape,
            scalar_restriction: None,
            requires: Vec::new(),
        }
    }

    fn zeroed_result(structural_type: StructuralTypeId) -> StructuralOperationResult {
        StructuralOperationResult {
            place: PlaceId::new(1).unwrap(),
            structural_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            qualifications: Vec::new().into(),
            projected_qualifications: Vec::new().into(),
            additional_input_qualifications: Vec::new().into(),
            qualification_establishments: Vec::new().into(),
            claims: Vec::new().into(),
        }
    }

    fn build_function(
        types: Vec<StructuralTypeDeclaration>,
        owned_sequences: Vec<(StructuralTypeId, u64)>,
        root: StructuralTypeId,
        shape: ValueShape,
        target: NativeTarget,
    ) -> (
        legalized_operations::LegalizedSlab,
        LegalizedScalarInstruction,
    ) {
        let block_id = BlockId::new(1).unwrap();
        let row = LegalizedScalarInstruction {
            operation: OperationId::new(10).unwrap(),
            result: None,
            kind: LegalizedScalarInstructionKind::EstablishZeroedStructural {
                result: zeroed_result(root),
                shape,
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 0,
                output: 1,
            },
            ownership: Vec::new().into(),
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::native_for_target(target),
            &CallSignature {
                parameters: Vec::new(),
                result: None,
            },
        )
        .unwrap();
        let catalog = structural_storage::structural_type_catalog::StructuralTypeCatalog::new(
            types,
            Vec::new(),
        )
        .with_owned_sequence_bounds(owned_sequences);
        let function = crate::test_support::fixtures::FunctionFixture {
            machine: MachineId::new(1).unwrap(),
            attachment: None,
            provenance: Default::default(),
            call_plan,
            parameters: Vec::new(),
            entry_block: block_id,
            structural: Some(LegalizedStructuralContract {
                result: None,
                structural_types: catalog,
                parameters: std::sync::Arc::from([]),
                structural_places: std::sync::Arc::from([]),
                entry_claims: std::sync::Arc::from([]),
                block_entry_claims: std::sync::Arc::from([]),
                published_service_ceiling: std::sync::Arc::from([]),
            }),
            blocks: vec![crate::test_support::fixtures::BlockFixture {
                id: block_id,
                parameters: Vec::new(),
                structural_parameters: Default::default(),
                instructions: vec![row.clone()],
                terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                    edge: EdgeId::new(1).unwrap(),
                    value: LegalizedScalarReturnValue::Unit,
                    work: Vec::new().into(),
                    effect: EffectLink {
                        input: 1,
                        output: 2,
                    },
                    ownership: Vec::new().into(),
                }),
            }],
        };
        let fixture = crate::test_support::fixture_slab(function);
        (fixture, row)
    }

    #[test]
    fn record_with_padded_typed_immutable_views_emits_exact_descriptor_zero_stores() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let u32_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 32).unwrap());
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_type = StructuralTypeId::new(1).unwrap();
        let item_record = StructuralTypeId::new(2).unwrap();
        let u64_view = StructuralTypeId::new(3).unwrap();
        let item_view = StructuralTypeId::new(4).unwrap();
        let holder_record = StructuralTypeId::new(5).unwrap();
        let field_count = identities.intern("count");
        let field_numbers = identities.intern("numbers");
        let field_items = identities.intern("items");
        let field_payload = identities.intern("payload");

        let types = vec![
            plain_declaration(
                u64_type,
                identities.intern("u64"),
                StructuralTypeShape::PrimitiveScalar(u64_scalar),
            ),
            plain_declaration(
                item_record,
                identities.intern("Item"),
                StructuralTypeShape::Record {
                    fields: vec![StructuralFieldDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralFieldId::new(1).unwrap(),
                        identity: field_payload,
                        relevance: BindingRelevance::Relevant,
                        field_type: StructuralFieldType::Scalar(u64_scalar),
                        inline_carrier: None,
                        storage: None,
                    }],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
            plain_declaration(
                u64_view,
                identities.intern("@[u64]"),
                StructuralTypeShape::ElementView {
                    element: u64_type,
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
            plain_declaration(
                item_view,
                identities.intern("@[Item]"),
                StructuralTypeShape::ElementView {
                    element: item_record,
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
            plain_declaration(
                holder_record,
                identities.intern("Holder"),
                StructuralTypeShape::Record {
                    fields: vec![
                        StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: field_count,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Scalar(u32_scalar),
                            inline_carrier: None,
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(2).unwrap(),
                            identity: field_numbers,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(u64_view),
                            inline_carrier: None,
                            storage: None,
                        },
                        StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(3).unwrap(),
                            identity: field_items,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(item_view),
                            inline_carrier: None,
                            storage: None,
                        },
                    ],
                    storage: StructuralRecordStorage::Packed,
                },
            ),
        ];

        let target = NativeTarget::linux_x64();
        let holder_shape = ValueShape::integer(40, 8);
        let (fixture, row) = build_function(types, Vec::new(), holder_record, holder_shape, target);
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());

        assert!(home(&source, Some(&row.kind), row.result).is_some());
        let mut stores = storage(&source, &zeroed_result(holder_record))
            .expect("zeroed record with @[u64] and @[Item] must produce exact descriptor stores");
        stores.sort_unstable();
        // count: offset 0 (4B), padding 4..8, numbers: (ptr@8, len@16), items: (ptr@24, len@32).
        assert_eq!(stores, vec![(0, 4), (8, 8), (16, 8), (24, 8), (32, 8)]);

        with_builder(target, |builder, _| {
            builder.allow_vector128_copy = false;
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(BlockId::new(1).unwrap()),
                start: 0,
            });
            builder.next_block = 1;
            zeroed::establish(&source, &EmissionRow::fixture(&row), builder).unwrap();
            let kinds: Vec<_> = builder.instructions.iter().map(|ins| ins.kind).collect();
            assert!(
                !kinds
                    .iter()
                    .any(|kind| matches!(kind, SelectedInstructionKind::ZeroBytes)),
                "typed immutable view zero-init must lower to direct stores, not ZeroBytes: {kinds:?}"
            );
            assert_eq!(
                kinds
                    .iter()
                    .filter(|kind| matches!(kind, SelectedInstructionKind::Store { .. }))
                    .count(),
                5,
                "expected 5 scalar zero stores (u32 + two 16B view descriptors): {kinds:?}"
            );
        });
    }

    #[test]
    fn standalone_array_sum_and_owned_sequence_typed_views_zero_cleanly() {
        let mut identities = TerminalIdentityTableBuilder::default();
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_type = StructuralTypeId::new(1).unwrap();
        let shared_view = StructuralTypeId::new(2).unwrap();
        let view_array = StructuralTypeId::new(3).unwrap();
        let sum_with_view = StructuralTypeId::new(4).unwrap();
        let owned_sequence = StructuralTypeId::new(5).unwrap();
        let items_field = identities.intern("items");

        let types = vec![
            plain_declaration(
                u64_type,
                identities.intern("u64"),
                StructuralTypeShape::PrimitiveScalar(u64_scalar),
            ),
            plain_declaration(
                shared_view,
                identities.intern("@[u64]"),
                StructuralTypeShape::ElementView {
                    element: u64_type,
                    access: Some(StructuralAccess::SharedBorrow),
                },
            ),
            plain_declaration(
                view_array,
                identities.intern("[@[u64]; 2]"),
                StructuralTypeShape::FixedArray {
                    element: shared_view,
                    length: ArrayExtent::Literal(2),
                },
            ),
            plain_declaration(
                sum_with_view,
                identities.intern("Choice"),
                StructuralTypeShape::Sum {
                    cases: vec![
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(1).unwrap(),
                            identity: identities.intern("Empty"),
                            fields: vec![StructuralFieldDeclaration {
                                declaration_identity: Default::default(),
                                id: StructuralFieldId::new(1).unwrap(),
                                identity: items_field,
                                relevance: BindingRelevance::Relevant,
                                field_type: StructuralFieldType::Structural(shared_view),
                                inline_carrier: None,
                                storage: None,
                            }],
                        },
                        StructuralCaseDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralCaseId::new(2).unwrap(),
                            identity: identities.intern("Other"),
                            fields: Vec::new(),
                        },
                    ],
                },
            ),
            plain_declaration(
                owned_sequence,
                identities.intern("[u64]"),
                StructuralTypeShape::ElementView {
                    element: u64_type,
                    access: None,
                },
            ),
        ];

        let target = NativeTarget::linux_x64();
        let owned_bounds = vec![(owned_sequence, 4)];
        let (fixture, _) = build_function(
            types,
            owned_bounds,
            shared_view,
            ValueShape::integer(16, 8),
            target,
        );
        let geometries = NativeGeometries::new(
            std::iter::once(fixture.header().native_layout_inputs()),
            target,
        )
        .unwrap();
        let (declaration, inputs) = fixture.header().native_layout_inputs();
        let source = NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());

        let mut standalone = storage(&source, &zeroed_result(shared_view)).unwrap();
        standalone.sort_unstable();
        assert_eq!(standalone, vec![(0, 8), (8, 8)]);

        let mut array_stores = storage(&source, &zeroed_result(view_array)).unwrap();
        array_stores.sort_unstable();
        assert_eq!(array_stores, vec![(0, 8), (8, 8), (16, 8), (24, 8)]);

        let mut sum_stores = storage(&source, &zeroed_result(sum_with_view)).unwrap();
        sum_stores.sort_unstable();
        let sum_layout = case_layout(sum_with_view, source.geometry()).unwrap();
        let payload_offset = sum_layout.cases[0].fields[0].byte_offset;
        let tag_width = u8::try_from(sum_layout.tag_shape.byte_size).unwrap();
        assert!(sum_stores.contains(&(sum_layout.tag_byte_offset, tag_width)));
        assert!(sum_stores.contains(&(payload_offset, 8)));
        assert!(sum_stores.contains(&(payload_offset + 8, 8)));

        let owned_stores = storage(&source, &zeroed_result(owned_sequence)).unwrap();
        assert_eq!(owned_stores, vec![(0, 8)]);
    }

    #[test]
    fn mutable_and_write_only_typed_views_fail_closed_for_zero_initialization() {
        for forbidden_access in [
            StructuralAccess::MutableBorrow,
            StructuralAccess::WriteOnlyBorrow,
            StructuralAccess::Owned,
        ] {
            let mut identities = TerminalIdentityTableBuilder::default();
            let u64_scalar =
                ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
            let u64_type = StructuralTypeId::new(1).unwrap();
            let view_type = StructuralTypeId::new(2).unwrap();
            let record_type = StructuralTypeId::new(3).unwrap();
            let field_items = identities.intern("items");

            let types = vec![
                plain_declaration(
                    u64_type,
                    identities.intern("u64"),
                    StructuralTypeShape::PrimitiveScalar(u64_scalar),
                ),
                plain_declaration(
                    view_type,
                    identities.intern("@mutable [u64]"),
                    StructuralTypeShape::ElementView {
                        element: u64_type,
                        access: Some(forbidden_access),
                    },
                ),
                plain_declaration(
                    record_type,
                    identities.intern("MutHolder"),
                    StructuralTypeShape::Record {
                        fields: vec![StructuralFieldDeclaration {
                            declaration_identity: Default::default(),
                            id: StructuralFieldId::new(1).unwrap(),
                            identity: field_items,
                            relevance: BindingRelevance::Relevant,
                            field_type: StructuralFieldType::Structural(view_type),
                            inline_carrier: None,
                            storage: None,
                        }],
                        storage: StructuralRecordStorage::Packed,
                    },
                ),
            ];
            let target = NativeTarget::linux_x64();
            let (fixture, row) = build_function(
                types,
                Vec::new(),
                record_type,
                ValueShape::integer(16, 8),
                target,
            );
            let geometries = NativeGeometries::new(
                std::iter::once(fixture.header().native_layout_inputs()),
                target,
            )
            .unwrap();
            let (declaration, inputs) = fixture.header().native_layout_inputs();
            let source =
                NativeFunction::new(&fixture, geometries.get(declaration, inputs).unwrap());

            assert!(
                home(&source, Some(&row.kind), row.result).is_none(),
                "{forbidden_access:?} view must not pass zeroed home validation"
            );
            assert!(
                storage(&source, &zeroed_result(record_type)).is_none(),
                "{forbidden_access:?} view record must fail closed in zeroed storage"
            );
            assert!(
                storage(&source, &zeroed_result(view_type)).is_none(),
                "{forbidden_access:?} standalone view must fail closed in zeroed storage"
            );
        }
    }
}

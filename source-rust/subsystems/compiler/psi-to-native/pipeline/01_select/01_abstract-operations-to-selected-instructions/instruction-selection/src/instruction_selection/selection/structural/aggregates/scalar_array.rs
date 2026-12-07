use super::super::{Builder, LegalizedScalarInstruction, local_storage};
use crate::instruction_selection::SelectedInstructionError;

pub(crate) fn establish(
    source: &crate::instruction_selection::native_geometry::NativeFunction<'_>,
    row: &LegalizedScalarInstruction,
    builder: &mut Builder<'_>,
) -> Result<(), SelectedInstructionError> {
    let (established, storage, elements) =
        crate::instruction_selection::selection::scalar_array_input::storage(source, row)
            .ok_or_else(|| SelectedInstructionError::custody())?;
    let shape = storage.shape();
    if let Some(literal) = builder
        .publication
        .and_then(|publication| publication.byte_literal(row.operation))
    {
        let byte_size =
            usize::try_from(shape.byte_size).map_err(|_| SelectedInstructionError::custody())?;
        if literal.place != established.place
            || literal.bytes.len() != byte_size
            || usize::from(literal.alignment) < usize::from(shape.alignment)
        {
            return Err(SelectedInstructionError::custody());
        }
        let pointer = super::super::transport_register(builder, established.place, 0)?;
        let key = builder
            .constraints
            .keys
            .byte_literal_image_address
            .ok_or_else(SelectedInstructionError::custody)?;
        builder.emit(
            selected_instructions::SelectedInstructionKind::ImageAddress {
                reference: selected_instructions::SelectedImageAddressReference::ByteLiteral {
                    operation: row.operation,
                    place: established.place,
                },
            },
            key,
            &[pointer],
            super::super::provenance(row),
        )?;
        builder
            .transport
            .pointers
            .push((established.place, pointer));
        return Ok(());
    }
    let slot = builder.transport.push_structural_local_slot(
        row.operation,
        established.place,
        shape.byte_size.max(1),
        shape.alignment,
    );
    let pointer = local_storage::address(builder, row, slot, 0, shape.byte_size.max(1), true)?;
    for (ordinal, &element) in elements.iter().enumerate() {
        if let Some((src_slot, integer)) = builder.resolve_wide(element) {
            if semantic_vocabulary::ClosedScalarType::Integer(integer) != storage.element() {
                return Err(SelectedInstructionError::custody());
            }
            let offset = storage
                .element_byte_offset(ordinal)
                .ok_or_else(SelectedInstructionError::custody)?;
            crate::instruction_selection::selection::construction::scalar_graph::wide_integer::storage::store_wide_to_memory(
                builder, row, src_slot, integer, pointer, offset,
            )?;
            continue;
        }
        let (offset, width) = storage
            .element_offset(ordinal)
            .ok_or_else(SelectedInstructionError::custody)?;
        let (_, value, _, actual) = builder
            .resolve(element)
            .ok_or_else(|| SelectedInstructionError::custody())?;
        if actual != storage.element() {
            return Err(SelectedInstructionError::custody());
        }
        super::super::store_scalar_to_place(
            builder,
            row,
            established.place,
            pointer,
            offset,
            width,
            element,
            value,
        )?;
    }
    builder
        .transport
        .pointers
        .push((established.place, pointer));
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::establish;
    use crate::instruction_selection::native_geometry::{NativeFunction, NativeGeometries};
    use crate::instruction_selection::selection::construction::scalar_graph::operation_control::OpenBlock;
    use crate::instruction_selection::selection::structural::access_lifecycles::tests::with_builder;
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarFunction, LegalizedScalarInstruction,
        LegalizedScalarInstructionKind, LegalizedScalarReturn, LegalizedScalarReturnValue,
        LegalizedScalarTerminator, LegalizedStructuralContract,
    };
    use operation_evidence::provenance::EffectLink;
    use selected_instructions::{
        SelectedBlockId, SelectedBlockOrigin, SelectedImageAddressReference,
        SelectedInstructionKind,
    };
    use semantic_vocabulary::{
        BlockId, ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, IntegerValue, MachineId,
        OperationId, PlaceId, StructuralTypeId, ValueId,
    };
    use std::sync::Arc;
    use target::NativeTarget;
    use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication};
    use terminal_psi::{
        ArrayExtent, StructuralMultiplicity, StructuralOperationResult, StructuralTypeDeclaration,
        StructuralTypeShape, TerminalIdentityTableBuilder,
    };

    fn run_scalar_array(pooled: bool) -> (bool, usize, usize) {
        let mut out = (false, 0, 0);
        with_builder(NativeTarget::host(), |builder, _| {
            let block_id = BlockId::new(1).unwrap();
            builder.open_block = Some(OpenBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(block_id),
                start: 0,
            });
            builder.next_block = 1;
            let mut names = TerminalIdentityTableBuilder::default();
            let u32_ty = StructuralTypeId::new(1).unwrap();
            let arr_ty = StructuralTypeId::new(2).unwrap();
            let u32_scalar = semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            );
            let types = vec![
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: u32_ty,
                    identity: names.intern("u32"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::PrimitiveScalar(u32_scalar),
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
                StructuralTypeDeclaration {
                    declaration_identity: Default::default(),
                    quotient_carrier: None,
                    id: arr_ty,
                    identity: names.intern("[u32; 2]"),
                    owns_linear_claim: false,
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    no_code_affine_cleanup: true,
                    descriptor_cleanup: false,
                    has_erased_lifetimes: false,
                    nominal_cleanup: None,
                    shape: StructuralTypeShape::FixedArray {
                        element: u32_ty,
                        length: ArrayExtent::Literal(2),
                    },
                    scalar_restriction: None,
                    requires: Vec::new(),
                },
            ];
            let layouts =
                calling_conventions::terminal_layout::StructuralLayouts::new(types.iter()).unwrap();
            let storage = layouts.scalar_array_storage(arr_ty).unwrap();
            let arr_op = OperationId::new(10).unwrap();
            let arr_place = PlaceId::new(1).unwrap();
            let v0 = ValueId::new(1).unwrap();
            let v1 = ValueId::new(2).unwrap();
            let closed_u32 = ClosedScalarType::Integer(
                ClosedIntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            );
            let site0 = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 0,
            };
            let site1 = operation_evidence::provenance::ValueDefinitionSite::Node {
                block: block_id,
                node: 1,
            };
            let r0 = builder.register(v0, site0, closed_u32).unwrap();
            let r1 = builder.register(v1, site1, closed_u32).unwrap();
            builder.definitions.push((v0, r0, site0, closed_u32));
            builder.definitions.push((v1, r1, site1, closed_u32));
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(1), r0, Default::default())
                .unwrap();
            builder
                .emit_materialize_i64(IntegerValue::Unsigned(2), r1, Default::default())
                .unwrap();
            let row = LegalizedScalarInstruction {
                operation: arr_op,
                result: None,
                kind: LegalizedScalarInstructionKind::EstablishScalarArray {
                    result: StructuralOperationResult {
                        place: arr_place,
                        structural_type: arr_ty,
                        multiplicity: StructuralMultiplicity::Unrestricted,
                        qualifications: Vec::new(),
                        projected_qualifications: Vec::new(),
                        additional_input_qualifications: Vec::new(),
                        qualification_establishments: Vec::new(),
                        claims: Vec::new(),
                    },
                    elements: vec![v0, v1],
                    storage,
                },
                work: Vec::new(),
                effect: EffectLink {
                    input: 0,
                    output: 1,
                },
                ownership: Vec::new(),
            };
            let publication = NativeFunctionPublication {
                machine: MachineId::new(1).unwrap(),
                operation_count: 1,
                sites: vec![(
                    operation_evidence::provenance::PsiProvenance::Operation(arr_op),
                    0,
                )],
                byte_literals: vec![NativeByteLiteral {
                    operation: arr_op,
                    place: arr_place,
                    alignment: 4,
                    bytes: Arc::from([1, 0, 0, 0, 2, 0, 0, 0].as_slice()),
                }],
                call_targets: Vec::new(),
            };
            builder.publication = pooled.then(|| &*Box::leak(Box::new(publication)));
            let call_plan = evaluate_call_plan(
                CallingPolicy::native_for_target(NativeTarget::host()),
                &CallSignature {
                    parameters: Vec::new(),
                    result: None,
                },
            )
            .unwrap();
            let function = LegalizedScalarFunction {
                machine: MachineId::new(1).unwrap(),
                attachment: None,
                provenance: Default::default(),
                call_plan,
                parameters: Vec::new(),
                entry_block: block_id,
                structural: Some(LegalizedStructuralContract {
                    result: None,
                    structural_types: types.into(),
                    parameters: Vec::new(),
                    structural_places: Vec::new(),
                    entry_claims: Vec::new(),
                    published_service_ceiling: Vec::new(),
                }),
                blocks: vec![LegalizedScalarBlock {
                    id: block_id,
                    parameters: Vec::new(),
                    structural_parameters: Arc::from([]),
                    instructions: vec![row.clone()],
                    terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                        edge: EdgeId::new(1).unwrap(),
                        value: LegalizedScalarReturnValue::Unit,
                        work: Vec::new(),
                        effect: EffectLink {
                            input: 1,
                            output: 2,
                        },
                        ownership: Vec::new(),
                    }),
                }],
            };
            let geometries = NativeGeometries::new(
                std::iter::once(function.native_layout_inputs()),
                NativeTarget::host(),
            )
            .unwrap();
            let required =
                crate::instruction_selection::selection::value_transport::required_values_with_publication(
                    &function,
                    &[],
                    builder.publication,
                );
            assert_eq!(required.contains(&v0), !pooled);
            assert_eq!(required.contains(&v1), !pooled);
            let (decl, inputs) = function.native_layout_inputs();
            let source = NativeFunction::new(&function, geometries.get(decl, inputs).unwrap());
            establish(&source, &row, builder).unwrap();
            let has_image_address = builder.instructions.iter().any(|ins| {
                matches!(
                    ins.kind,
                    SelectedInstructionKind::ImageAddress {
                        reference: SelectedImageAddressReference::ByteLiteral {
                            operation,
                            place,
                        }
                    } if operation == arr_op && place == arr_place
                )
            });
            out = (
                has_image_address,
                builder.transport.local_slots.len(),
                builder.instructions.len(),
            );
        });
        out
    }

    #[test]
    fn pooled_constant_scalar_array_emits_image_address_without_local_slot() {
        let (has_image_address, local_slots, instruction_count) = run_scalar_array(true);
        assert!(has_image_address);
        assert_eq!(local_slots, 0);
        // Two setup constants + one ImageAddress (zero FrameAddress or element stores).
        assert_eq!(instruction_count, 3);
    }

    #[test]
    fn unpooled_scalar_array_retains_local_slot_and_element_stores() {
        let (has_image_address, local_slots, instruction_count) = run_scalar_array(false);
        assert!(!has_image_address);
        assert_eq!(local_slots, 1);
        assert!(instruction_count > 3);
    }
}

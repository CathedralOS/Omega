// Verifies hoisted entry-block descriptor length loads (`byte_offset: 8`) on immutable borrowed slice parameters for fact-transport auditing.
#[cfg(test)]
use legalized_operations::LegalizedScalarInstruction;

use legalized_operations::{LegalizedScalarInstructionKind, LegalizedStructuralContract};
use register_model::RegisterOperandAccess;
use selected_instructions::{
    SelectedBlock, SelectedFunction, SelectedInstructionKind, SelectedMemoryAccessOrigin,
    SelectedMemoryAccessRole, VirtualRegisterId, VirtualRegisterOrigin, terminator_instruction,
};
use semantic_vocabulary::{
    ClosedScalarType, IntegerSign, OperationId, PlaceId, ScalarType, StructuralPlaceKind, ValueId,
};
use terminal_psi::{StructuralAccess, StructuralTypeShape, TerminalModule};

pub(super) fn observed_length(
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
    elements: bool,
) -> Option<(PlaceId, ValueId)> {
    use LegalizedScalarInstructionKind as Kind;
    let (source, indices) = match (instruction.structural()?, elements) {
        (
            Kind::ByteSequenceLength {
                source,
                indices,
                length_byte_offset: 8,
            },
            false,
        )
        | (
            Kind::ElementViewLength {
                source,
                indices,
                length_byte_offset: 8,
            },
            true,
        ) => (source, indices),
        _ => return None,
    };
    let result = instruction.result?;
    let word = semantic_vocabulary::ClosedIntegerType::new(IntegerSign::Unsigned, 64).ok()?;
    (result.scalar_type == ClosedScalarType::Integer(word)
        && source.path.is_empty()
        && indices.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && instruction.ownership.is_empty())
    .then_some((source.place, result.value))
}

pub(super) fn fixed_shape<'a>(
    module: &'a TerminalModule,
    contract: &LegalizedStructuralContract,
    place: PlaceId,
) -> Option<&'a StructuralTypeShape> {
    let declaration = contract.structural_place(place)?;
    let StructuralPlaceKind::Parameter { position } = declaration.kind else {
        return None;
    };
    let mut matches = contract
        .parameters
        .iter()
        .filter(|row| row.semantic.place == place);
    let (Some(parameter), None) = (matches.next(), matches.next()) else {
        return None;
    };
    let semantic = &parameter.semantic;
    let target = &parameter.target;
    let value_type = module.structural_type(semantic.structural_type)?;
    (contract.structural_type(semantic.structural_type) == Some(value_type)
        && semantic.position == position
        && target.place == place
        && target.structural_type == semantic.structural_type
        && target.access == semantic.access
        && target.multiplicity == semantic.multiplicity
        && (value_type.shape.is_canonical_view_descriptor()
            || semantic.access == StructuralAccess::SharedBorrow)
        && terminal_semantics::view_descriptor_parameter(semantic, std::iter::once(value_type)))
    .then_some(&value_type.shape)
}

/// Verify that `block.instructions[at]` is a `Load64 { byte_offset: 8 }` or a
/// `Load64Pair { byte_offset: 0 | 8 }` reading the unsigned 64-bit length word
/// at byte offset 8 of an original borrowed parameter descriptor, with matching
/// memory access record(s) and unique single-definition registers.
///
/// Any changed descriptor, load offset, operand index, or conflicting access
/// record is rejected fail-closed.
pub(super) fn verified_descriptor_length_load(
    function: &SelectedFunction,
    block: &SelectedBlock,
    at: usize,
    contract: &LegalizedStructuralContract,
    allowed_inlined_place: Option<(OperationId, PlaceId)>,
) -> Option<(PlaceId, VirtualRegisterId)> {
    let load = &block.instructions[at];
    // Only Load64/Load64Pair at the descriptor length offset carry a view length.
    #[allow(clippy::wildcard_enum_match_arm)]
    let (length_operand, expected_outputs, paired_offset) = match load.kind {
        SelectedInstructionKind::Load64 { byte_offset: 8 } => (1usize, 1usize, None),
        SelectedInstructionKind::Load64Pair { byte_offset: 0 } => (2usize, 2usize, Some(0u32)),
        SelectedInstructionKind::Load64Pair { byte_offset: 8 } => (1usize, 2usize, Some(16u32)),
        _ => return None,
    };
    let mut inputs = load.vreg_uses();
    let base = inputs.next()?;
    if inputs.next().is_some() {
        return None;
    }
    let mut outputs = load.vreg_defs();
    let first_output = outputs.next()?;
    let second_output = outputs.next();
    if outputs.next().is_some() {
        return None;
    }
    match expected_outputs {
        1 => {
            if second_output.is_some() {
                return None;
            }
        }
        2 => {
            let second = second_output?;
            if first_output == second {
                return None;
            }
        }
        _ => return None,
    }
    let length_def = load.operands.get(length_operand)?;
    if length_def.access != RegisterOperandAccess::Def {
        return None;
    }
    let result = length_def.virtual_register;
    let VirtualRegisterOrigin::StructuralParameter {
        place,
        parameter_index,
    } = function.virtual_register(base)?.origin
    else {
        return None;
    };
    let register = function.virtual_register(result)?;
    let ScalarType::Integer(word) = register.scalar_type else {
        return None;
    };
    let scratch = matches!(
        register.origin,
        VirtualRegisterOrigin::InstructionScratch { instruction, operand }
            if instruction == load.id && operand == length_operand as u16
    );
    let observation = matches!(
        register.origin,
        VirtualRegisterOrigin::StructuralObservation { instruction, place: observed, byte_offset: 8 }
            if instruction == load.id && observed == place
    );
    if contract.parameters.get(parameter_index)?.semantic.place != place
        || word.bits() != Some(64)
        || word.sign() != IntegerSign::Unsigned
        || word.is_address()
        || !(scratch || observation)
    {
        return None;
    }
    let matches_descriptor_origin = |row: &selected_instructions::SelectedMemoryAccess| -> bool {
        if row.byte_count != 8 || row.role != SelectedMemoryAccessRole::ReadPlace {
            return false;
        }
        let caller_owned = row.place == place
            && row.origin == SelectedMemoryAccessOrigin::Block(block.source_block());
        let inlined_owned = allowed_inlined_place.is_some_and(|(call_op, callee_place)| {
            row.place == callee_place
                && row.origin == SelectedMemoryAccessOrigin::Operation(call_op)
        });
        caller_owned || inlined_owned
    };
    let mut length_reads = 0usize;
    let mut paired_reads = 0usize;
    let mut total_records = 0usize;
    for row in function
        .memory_accesses
        .iter()
        .filter(|row| row.instruction == load.id)
    {
        total_records += 1;
        if !matches_descriptor_origin(row) {
            return None;
        }
        if row.byte_offset == 8 {
            length_reads += 1;
        } else if paired_offset.is_some_and(|offset| row.byte_offset == offset) {
            paired_reads += 1;
        } else {
            return None;
        }
    }
    let expected_max_records = if paired_offset.is_some() { 2 } else { 1 };
    if length_reads != 1
        || paired_reads > usize::from(paired_offset.is_some())
        || total_records == 0
        || total_records > expected_max_records
    {
        return None;
    }
    // Reject any use before the load or any second definition of `base` or `result`
    // anywhere in the function so the entry load dominates every use of the length word.
    if block.instructions[..at]
        .iter()
        .any(|row| row.vreg_uses().any(|id| id == result))
    {
        return None;
    }
    for candidate_block in &function.blocks {
        for row in
            candidate_block
                .instructions
                .iter()
                .chain(std::iter::once(terminator_instruction(
                    &candidate_block.terminator,
                )))
        {
            if !std::ptr::eq(row, load) && row.vreg_defs().any(|id| id == base || id == result) {
                return None;
            }
        }
    }
    Some((place, result))
}

/// On canonical slices, the parameter carries the borrow and the shape
/// carries no access. Only use this after `fixed_shape` has checked that
/// parameter against the lowered contract and descriptor type.
pub(super) fn matching_length(
    shape: &StructuralTypeShape,
    instruction: legalized_operations::native_geometry::NativeRow<'_>,
) -> Option<(PlaceId, ValueId)> {
    let elements = match shape {
        StructuralTypeShape::ByteSequence(carrier) if carrier.is_shared_readable_view() => false,
        StructuralTypeShape::ElementView {
            access: None | Some(StructuralAccess::SharedBorrow),
            ..
        } => true,
        StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView {
            access:
                Some(
                    StructuralAccess::MutableBorrow
                    | StructuralAccess::Owned
                    | StructuralAccess::WriteOnlyBorrow,
                ),
            ..
        }
        | StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::Record { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::Sum { .. }
        | StructuralTypeShape::Mixed { .. }
        | StructuralTypeShape::TargetSum { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => return None,
    };
    observed_length(instruction, elements)
}

/// Immutable borrowed-view parameter descriptors keep one fixed length across
/// the entire function, whether their length loads stay in loop blocks, get
/// hoisted into an entry or `EdgeTransfer` preheader, or are pruned by
/// inlining. Forward every legal whole-view length observation of each such
/// parameter to one canonical observation (preferring an entry-block read so
/// this agrees with `collect_parameter_lengths`), and map any verified
/// entry-block scratch length loads to that same canonical identity.
pub(super) fn collect_hoisted(
    module: &TerminalModule,
    function: &legalized_operations::native_geometry::NativeBody<'_>,
    plan: &selected_instructions::SelectedInstructionPlan,
    definitions: &mut super::OperandDefinitions,
) {
    let Some(contract) = &function.structural else {
        return;
    };
    let mut canonical_by_place: Vec<(PlaceId, ValueId)> = Vec::new();
    let entry_block = function.block(function.entry_block);
    for parameter in contract.parameters.iter() {
        let place = parameter.semantic.place;
        let Some(shape) = fixed_shape(module, contract, place) else {
            continue;
        };
        let names: Vec<ValueId> = function
            .instructions()
            .filter_map(|row| {
                let (source, value) = matching_length(shape, row)?;
                (source == place).then_some(value)
            })
            .collect();
        let entry_first = entry_block.and_then(|block| {
            block.instructions.iter().find_map(|row| {
                let (source, value) = matching_length(shape, row)?;
                (source == place).then_some(value)
            })
        });
        let Some(canonical) = entry_first.or_else(|| names.first().copied()) else {
            continue;
        };
        canonical_by_place.push((place, canonical));
        definitions.forwarded.extend(
            names
                .into_iter()
                .filter(|&value| value != canonical)
                .map(|value| (function.machine, value, canonical)),
        );
    }
    let Some(selected) = plan.function(function.machine) else {
        return;
    };
    let Some(entry) = selected.block(selected.entry_block) else {
        return;
    };
    if entry.source_block() != function.entry_block {
        return;
    }
    for at in 0..entry.instructions.len() {
        let Some((place, register)) =
            verified_descriptor_length_load(selected, entry, at, contract, None)
        else {
            continue;
        };
        let Some(&(_, canonical)) = canonical_by_place
            .iter()
            .find(|&&(candidate, _)| candidate == place)
        else {
            continue;
        };
        definitions
            .hoisted
            .push((function.machine, register, canonical));
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use legalized_operations::LegalizedValueDefinition;
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{BlockId, ClosedIntegerType, OperationId, StructuralTypeId};
    use terminal_psi::{ByteSequenceCarrier, StructuralArgument, StructuralPathSegment};

    #[test]
    fn only_shared_observations_of_the_same_whole_view_are_entry_extents() {
        let place = PlaceId::new(1).unwrap();
        let value = ValueId::new(3).unwrap();
        let length = |path, access, length_byte_offset, bits| LegalizedScalarInstruction {
            operation: OperationId::new(1).unwrap(),
            result: Some(LegalizedValueDefinition {
                value,
                scalar_type: ClosedScalarType::Integer(
                    ClosedIntegerType::new(IntegerSign::Unsigned, bits).unwrap(),
                ),
                definition_site: ValueDefinitionSite::Node {
                    block: BlockId::new(1).unwrap(),
                    node: 0,
                },
            }),
            kind: LegalizedScalarInstructionKind::ByteSequenceLength {
                source: StructuralArgument {
                    place,
                    path,
                    access,
                },
                indices: Vec::new().into(),
                length_byte_offset,
            },
            work: Vec::new().into(),
            effect: EffectLink {
                input: 0,
                output: 0,
            },
            ownership: Vec::new().into(),
        };
        let shared = StructuralAccess::SharedBorrow;
        let bytes = |access| {
            StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access })
        };
        let elements = |access| StructuralTypeShape::ElementView {
            element: StructuralTypeId::new(1).unwrap(),
            access,
        };
        let byte_length = length(vec![].into(), shared, 8, 64);
        let mut element_length = byte_length.clone();
        element_length.kind = LegalizedScalarInstructionKind::ElementViewLength {
            source: StructuralArgument {
                place,
                path: Vec::new().into(),
                access: shared,
            },
            indices: Vec::new().into(),
            length_byte_offset: 8,
        };
        for access in [None, Some(shared)] {
            assert_eq!(
                matching_length(
                    &bytes(access),
                    crate::fact_transport::fixture_instruction(&byte_length)
                        .rows(0)
                        .at(0)
                ),
                Some((place, value))
            );
            assert_eq!(
                matching_length(
                    &elements(access),
                    crate::fact_transport::fixture_instruction(&element_length)
                        .rows(0)
                        .at(0)
                ),
                Some((place, value))
            );
            assert_eq!(
                matching_length(
                    &bytes(access),
                    crate::fact_transport::fixture_instruction(&element_length)
                        .rows(0)
                        .at(0)
                ),
                None
            );
            assert_eq!(
                matching_length(
                    &elements(access),
                    crate::fact_transport::fixture_instruction(&byte_length)
                        .rows(0)
                        .at(0)
                ),
                None
            );
        }
        let mutable = Some(StructuralAccess::MutableBorrow);
        assert_eq!(
            matching_length(
                &bytes(mutable),
                crate::fact_transport::fixture_instruction(&byte_length)
                    .rows(0)
                    .at(0)
            ),
            None
        );
        assert_eq!(
            matching_length(
                &elements(mutable),
                crate::fact_transport::fixture_instruction(&element_length)
                    .rows(0)
                    .at(0)
            ),
            None
        );
        let observe = |path, access, offset, bits| {
            matching_length(
                &bytes(None),
                crate::fact_transport::fixture_instruction(&length(path, access, offset, bits))
                    .rows(0)
                    .at(0),
            )
        };
        assert_eq!(observe(vec![].into(), shared, 8, 64), Some((place, value)));
        assert_eq!(
            observe(vec![StructuralPathSegment::Referent].into(), shared, 8, 64),
            None
        );
        assert_eq!(
            observe(vec![].into(), StructuralAccess::MutableBorrow, 8, 64),
            None
        );
        assert_eq!(observe(vec![].into(), shared, 0, 64), None);
        assert_eq!(observe(vec![].into(), shared, 8, 32), None);
    }

    #[test]
    fn immutable_view_parameter_lengths_forward_to_canonical_and_map_entry_scratch() {
        use calling_conventions::{
            CallSignature, CallingPolicy, MachineRegister, ValueLocation, ValuePlacement,
            ValueShape, evaluate_call_plan,
        };
        use legalized_operations::{
            LegalizedCallUnitParameter, LegalizedScalarReturn, LegalizedScalarReturnValue,
            LegalizedScalarTerminator,
        };
        use selected_instructions::{
            SelectedBlockId, SelectedBlockOrigin, SelectedBlocks, SelectedFunctionContracts,
            SelectedInstruction, SelectedInstructionId, SelectedInstructionPlan,
            SelectedInstructionProvenance, SelectedMemoryAccess, SelectedOperand,
            SelectedProgramContracts, SelectedTerminator, VirtualRegister,
        };
        use semantic_vocabulary::{EdgeId, IntegerType, MachineId, StructuralTypeId};
        use target_operations::{TargetStructuralParameter, TerminalPsiProvenance};
        use terminal_psi::{
            StructuralMultiplicity, StructuralParameterDeclaration, StructuralPlaceDeclaration,
            StructuralTypeDeclaration, TerminalIdentityIndex,
        };

        let placeholder = selected_instructions::test_support::placeholder_plan(1);
        let target = placeholder.target;
        let env = register_environment::baseline_target_register_environment(target).unwrap();
        let keys = env.selected_keys();
        let gpr = env.constraint(keys.add_i64).unwrap().operands[0].class;

        let (mut module, machine, _, _, _) =
            super::super::tests::sample_terminal_module_with_contract();
        let u64_closed =
            ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let u64_scalar = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let ptr_scalar = ScalarType::Integer(IntegerType::address(64).unwrap());
        let place = PlaceId::new(1).unwrap();
        let slice_type = StructuralTypeId::new(1).unwrap();
        let elem_type = StructuralTypeId::new(2).unwrap();
        let view_declaration = StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: slice_type,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: vec![],
            scalar_restriction: None,
            shape: StructuralTypeShape::ElementView {
                element: elem_type,
                access: None,
            },
        };
        module.types.structural_types.push(view_declaration.clone());

        let semantic_parameter = StructuralParameterDeclaration {
            place,
            position: 0,
            structural_type: slice_type,
            multiplicity: StructuralMultiplicity::Unrestricted,
            access: StructuralAccess::SharedBorrow,
            qualifications: vec![].into(),
            projected_qualifications: vec![].into(),
            additional_input_qualifications: vec![].into(),
        };
        let ptr_shape = ValueShape::integer(8, 8);
        let target_parameter = TargetStructuralParameter {
            place,
            structural_type: slice_type,
            access: StructuralAccess::SharedBorrow,
            multiplicity: StructuralMultiplicity::Unrestricted,
            projected_qualifications: vec![].into(),
            shape: ptr_shape,
            placement: ValuePlacement {
                shape: ptr_shape,
                locations: vec![ValueLocation::Register {
                    register: MachineRegister::X86Rdi,
                    value_byte_offset: 0,
                    byte_size: 8,
                }],
            },
        };
        let structural_contract = LegalizedStructuralContract {
            result: None,
            structural_types: vec![view_declaration].into(),
            structural_places: std::sync::Arc::from([StructuralPlaceDeclaration {
                id: place,
                kind: StructuralPlaceKind::Parameter { position: 0 },
            }]),
            parameters: std::sync::Arc::from([LegalizedCallUnitParameter {
                semantic: semantic_parameter,
                target: target_parameter,
            }]),
            entry_claims: std::sync::Arc::from([]),
            block_entry_claims: std::sync::Arc::from([]),
            published_service_ceiling: std::sync::Arc::from([]),
        };

        let entry_id = BlockId::new(1).unwrap();
        let header_id = BlockId::new(2).unwrap();
        let body_id = BlockId::new(3).unwrap();
        let first_len = ValueId::new(5).unwrap();
        let second_len = ValueId::new(8).unwrap();
        let make_len_inst = |block, op, value| LegalizedScalarInstruction {
            operation: OperationId::new(op).unwrap(),
            result: Some(LegalizedValueDefinition {
                value,
                scalar_type: u64_closed,
                definition_site: ValueDefinitionSite::Node { block, node: 0 },
            }),
            kind: LegalizedScalarInstructionKind::ElementViewLength {
                source: StructuralArgument::whole(place, StructuralAccess::SharedBorrow),
                indices: vec![].into(),
                length_byte_offset: 8,
            },
            work: vec![].into(),
            effect: EffectLink {
                input: op,
                output: op + 1,
            },
            ownership: vec![].into(),
        };
        let make_block = |id, instructions| crate::fact_transport::fixtures::BlockFixture {
            id,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions,
            terminator: LegalizedScalarTerminator::Return(LegalizedScalarReturn {
                edge: EdgeId::new(1).unwrap(),
                effect: EffectLink {
                    input: 0,
                    output: 0,
                },
                value: LegalizedScalarReturnValue::Unit,
                ownership: vec![].into(),
                work: vec![].into(),
            }),
        };
        let call_plan = evaluate_call_plan(
            CallingPolicy::SystemVAMD64,
            &CallSignature {
                parameters: vec![ptr_shape],
                result: None,
            },
        )
        .unwrap();
        let function = crate::fact_transport::fixtures::FunctionFixture {
            machine,
            attachment: None,
            provenance: TerminalPsiProvenance::default(),
            call_plan,
            parameters: vec![],
            structural: Some(structural_contract),
            entry_block: entry_id,
            blocks: vec![
                make_block(entry_id, vec![]),
                make_block(header_id, vec![make_len_inst(header_id, 1, first_len)]),
                make_block(body_id, vec![make_len_inst(body_id, 2, second_len)]),
            ],
        };

        let base_vreg = VirtualRegisterId(0);
        let len_vreg = VirtualRegisterId(1);
        let load_id = SelectedInstructionId(1);
        let ret_id = SelectedInstructionId(2);
        let make_plan = |load_kind, len_origin| {
            let entry_block = SelectedBlock {
                id: SelectedBlockId(0),
                origin: SelectedBlockOrigin::Source(entry_id),
                instructions: vec![SelectedInstruction {
                    id: load_id,
                    kind: load_kind,
                    constraint: keys.load64.expect("load64 constraint"),
                    operands: vec![
                        SelectedOperand {
                            operand: 0,
                            virtual_register: base_vreg,
                            access: RegisterOperandAccess::Use,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                        SelectedOperand {
                            operand: 1,
                            virtual_register: len_vreg,
                            access: RegisterOperandAccess::Def,
                            class: gpr,
                            fixed_view: None,
                            tied_to: None,
                            early_clobber: false,
                        },
                    ]
                    .into(),
                    implicit_uses: Default::default(),
                    implicit_defs: Default::default(),
                    clobbers: Default::default(),
                    provenance: SelectedInstructionProvenance::default(),
                }],
                terminator: SelectedTerminator::Return {
                    instruction: SelectedInstruction {
                        id: ret_id,
                        kind: SelectedInstructionKind::ReturnUnit,
                        constraint: keys.return_unit,
                        operands: Default::default(),
                        implicit_uses: Default::default(),
                        implicit_defs: Default::default(),
                        clobbers: Default::default(),
                        provenance: SelectedInstructionProvenance::default(),
                    },
                    psi_return_edge: EdgeId::new(1).unwrap(),
                },
            };
            let selected_fn = SelectedFunction {
                contracts: std::sync::Arc::new(SelectedFunctionContracts {
                    payloads: Default::default(),
                    machine,
                    attachment: None,
                    provenance: TerminalPsiProvenance::default(),
                    structural: None,
                    local_storage_slots: vec![],
                    outgoing_arguments: vec![],
                    calls: vec![],
                    normalized_foreign_calls: vec![],
                    boundary_settlements: vec![],
                    structural_block_parameters: vec![],
                    memory_accesses: vec![SelectedMemoryAccess {
                        instruction: load_id,
                        origin: SelectedMemoryAccessOrigin::Block(entry_id),
                        place,
                        byte_offset: 8,
                        byte_count: 8,
                        role: SelectedMemoryAccessRole::ReadPlace,
                    }],
                    virtual_registers: vec![
                        VirtualRegister {
                            id: base_vreg,
                            scalar_type: ptr_scalar,
                            class: gpr,
                            origin: VirtualRegisterOrigin::StructuralParameter {
                                place,
                                parameter_index: 0,
                            },
                            entry_fixed_view: None,
                            definition_site: None,
                        },
                        VirtualRegister {
                            id: len_vreg,
                            scalar_type: u64_scalar,
                            class: gpr,
                            origin: len_origin,
                            entry_fixed_view: None,
                            definition_site: None,
                        },
                    ],
                }),
                entry_block: SelectedBlockId(0),
                blocks: SelectedBlocks::from(vec![entry_block]),
            };
            SelectedInstructionPlan {
                contracts: std::sync::Arc::new(SelectedProgramContracts::default()),
                psi: placeholder.psi,
                work_schedule: placeholder.work_schedule,
                target,
                entry: machine,
                functions: vec![selected_fn].into(),
            }
        };

        let run = |plan: &SelectedInstructionPlan,
                   func: &crate::fact_transport::fixtures::FunctionFixture| {
            let mut defs = super::super::OperandDefinitions::default();
            collect_hoisted(
                &module,
                &legalized_operations::native_geometry::NativeBody::from_slab(
                    &crate::fact_transport::fixture_slab(func.clone()),
                ),
                plan,
                &mut defs,
            );
            defs
        };

        // Repeated whole-view length observations of an immutable parameter forward
        // to their canonical observation even when the selected load is hoisted into
        // a non-entry preheader (not an entry-block InstructionScratch load).
        let preheader_hoisted_plan = make_plan(
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            VirtualRegisterOrigin::InstructionResult {
                instruction: load_id,
                source_value: first_len,
            },
        );
        let defs = run(&preheader_hoisted_plan, &function);
        assert!(defs.hoisted.is_empty());
        assert_eq!(defs.forwarded, vec![(machine, second_len, first_len)]);

        // An outlined x86 add consumes the descriptor word without a scalar source id.
        let observation = |observed_place, byte_offset, instruction| {
            use crate::fact_transport::{
                ExactArithmeticKind, ExactOperationTokenRecord, SelectedExactTokenRecord,
                reconcile_selected_tokens_with_provenance,
            };
            let plan = make_plan(
                SelectedInstructionKind::Load64 { byte_offset: 8 },
                VirtualRegisterOrigin::StructuralObservation {
                    instruction,
                    place: observed_place,
                    byte_offset,
                },
            );
            let definitions = run(&plan, &function);
            let sources = crate::fact_transport::selected_tokens::exact_operand_sources(
                plan.function(machine).unwrap(),
                machine,
                &definitions,
            );
            let original = ExactOperationTokenRecord {
                machine,
                operator: ExactArithmeticKind::Add,
                obligation: semantic_vocabulary::ObligationId::new(4).unwrap(),
                accepted_fact: optimization_core::AcceptedObligationFactIdentity::from_bytes(
                    [4; 32],
                ),
                left_value: Some(ValueId::new(15).unwrap()),
                right_value: Some(first_len),
            };
            let selected = SelectedExactTokenRecord {
                record: ExactOperationTokenRecord {
                    right_value: sources[len_vreg.0 as usize],
                    ..original
                },
                literals: [None, None],
            };
            reconcile_selected_tokens_with_provenance(
                &[original],
                &[],
                &definitions,
                &[],
                &[],
                vec![selected],
                true,
            )
        };
        for invalid in [
            observation(place, 0, load_id),
            observation(PlaceId::new(99).unwrap(), 8, load_id),
            observation(place, 8, ret_id),
        ] {
            assert_eq!(invalid.silent_substitution_count(), 1);
        }
        let valid = observation(place, 8, load_id);
        assert!(valid.is_clean(true), "{:?}", valid.violations);

        // A verified entry-block InstructionScratch length load maps to the same canonical value.
        let entry_scratch_plan = make_plan(
            SelectedInstructionKind::Load64 { byte_offset: 8 },
            VirtualRegisterOrigin::InstructionScratch {
                instruction: load_id,
                operand: 1,
            },
        );
        let defs = run(&entry_scratch_plan, &function);
        assert_eq!(defs.hoisted, vec![(machine, len_vreg, first_len)]);
        assert_eq!(defs.forwarded, vec![(machine, second_len, first_len)]);

        // A pointer-word load (byte_offset 0) is never registered as a hoisted length register.
        let ptr_word = make_plan(
            SelectedInstructionKind::Load64 { byte_offset: 0 },
            VirtualRegisterOrigin::InstructionScratch {
                instruction: load_id,
                operand: 1,
            },
        );
        let defs = run(&ptr_word, &function);
        assert!(defs.hoisted.is_empty());
        assert_eq!(defs.forwarded, vec![(machine, second_len, first_len)]);

        // When the entry block itself observes the parameter length, that entry read is canonical
        // (matching `collect_parameter_lengths`), even if another block appears earlier.
        let entry_len = ValueId::new(3).unwrap();
        let mut with_entry_read = function.clone();
        with_entry_read.blocks = vec![
            make_block(header_id, vec![make_len_inst(header_id, 1, first_len)]),
            make_block(entry_id, vec![make_len_inst(entry_id, 3, entry_len)]),
            make_block(body_id, vec![make_len_inst(body_id, 2, second_len)]),
        ];
        let defs = run(&entry_scratch_plan, &with_entry_read);
        assert_eq!(defs.hoisted, vec![(machine, len_vreg, entry_len)]);
        assert_eq!(
            defs.forwarded,
            vec![
                (machine, first_len, entry_len),
                (machine, second_len, entry_len),
            ]
        );

        // Non-parameter places or mismatched TerminalModule types are never forwarded.
        let mut mismatched_module = module.clone();
        mismatched_module.types.structural_types.clear();
        let mut defs = super::super::OperandDefinitions::default();
        collect_hoisted(
            &mismatched_module,
            &legalized_operations::native_geometry::NativeBody::from_slab(
                &crate::fact_transport::fixture_slab(function.clone()),
            ),
            &entry_scratch_plan,
            &mut defs,
        );
        assert!(defs.hoisted.is_empty());
        assert!(defs.forwarded.is_empty());

        assert_ne!(machine, MachineId::new(2).unwrap());
    }
}

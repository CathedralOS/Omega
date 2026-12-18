// Verifies that whole-view byte-sequence length reuse across blocks (including eliminated loop parameters) preserves the original descriptor identity.

#![deny(clippy::wildcard_enum_match_arm)]

use legalized_operations::{
    LegalizedScalarFunction, LegalizedScalarInstruction, LegalizedScalarTerminator as Exit,
};
use semantic_vocabulary::{BlockId, MachineId, PlaceId, ValueId};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralArgument, StructuralParameterDeclaration,
    StructuralStorageUse, TerminalMachine, TerminalModule, Terminator,
};

pub(super) fn collect<'parameter>(
    module: &TerminalModule,
    function: &LegalizedScalarFunction,
    parameters: impl Iterator<Item = &'parameter StructuralParameterDeclaration> + Clone,
    forwarded: &mut Vec<(MachineId, ValueId, ValueId)>,
) {
    let Some(machine) = module.machine(function.machine) else {
        return;
    };
    let Some(entry) = function.block(function.entry_block) else {
        return;
    };
    if machine.entry != entry.id {
        return;
    }
    let mut lengths = Vec::new();
    for instruction in &entry.instructions {
        let Some((place, value, original)) = read(machine, entry.id, instruction) else {
            continue;
        };
        if original == place
            && !lengths.iter().any(|&(previous, _)| previous == place)
            && machine.structural_parameters.iter().any(|root| {
                root.place == place
                    && parameters.clone().any(|lowered| lowered == root)
                    && root.is_unqualified_root()
                    && matches!(
                        root.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
                    && module
                        .structural_type(root.structural_type)
                        .is_some_and(|declaration| {
                            declaration.shape.is_borrowed_view_byte_sequence()
                        })
            })
        {
            lengths.push((place, value));
        }
    }
    if lengths.is_empty() {
        return;
    }
    super::sort_if_needed(&mut lengths);
    let descriptor = std::cell::OnceCell::new();
    for block in &function.blocks {
        if block.id == entry.id {
            continue;
        }
        let reads = block.instructions.iter().filter_map(|instruction| {
            let (place, value, original) = read(machine, block.id, instruction)?;
            if place != original
                && *descriptor.get_or_init(|| eliminated(machine, function))
                    != Some((place, original))
            {
                return None;
            }
            Some((place, value))
        });
        super::record_parameter_lengths(machine.id, &lengths, reads, forwarded);
    }
}

fn read(
    machine: &TerminalMachine,
    block: BlockId,
    instruction: &LegalizedScalarInstruction,
) -> Option<(PlaceId, ValueId, PlaceId)> {
    let (place, value) = super::whole_byte_length(instruction)?;
    let operation = machine
        .block(&block)?
        .operations
        .iter()
        .find(|operation| operation.id == instruction.operation)?;
    let OperationKind::ByteSequenceLength { source } = &operation.kind else {
        return None;
    };
    let expected = operation.result.as_scalar()?;
    (source.path.is_empty()
        && source.access == StructuralAccess::SharedBorrow
        && expected.id == value
        && expected.scalar_type == instruction.result?.scalar_type.as_checking())
    .then_some((place, value, source.place))
}

fn eliminated(
    machine: &TerminalMachine,
    function: &LegalizedScalarFunction,
) -> Option<(PlaceId, PlaceId)> {
    if machine.blocks.len() != function.blocks.len() {
        return None;
    }
    let Terminator::Jump {
        target,
        structural_arguments,
        ..
    } = &machine.block(&machine.entry)?.terminator
    else {
        return None;
    };
    let [anchor] = structural_arguments.as_slice() else {
        return None;
    };
    let header = machine.block(target)?;
    let [parameter] = header.structural_parameters.as_slice() else {
        return None;
    };
    let root = machine
        .structural_parameters
        .iter()
        .find(|candidate| candidate.place == anchor.place)?;
    if root.structural_type != parameter.structural_type
        || root.access != parameter.access
        || root.multiplicity != parameter.multiplicity
        || root.qualifications != parameter.qualifications
        || root.projected_qualifications != parameter.projected_qualifications
        || root.additional_input_qualifications != parameter.additional_input_qualifications
        || root.place == parameter.place
    {
        return None;
    }
    let descriptor = Descriptor {
        root: root.place,
        header: header.id,
        parameter,
    };
    descriptor
        .preserved(machine, function)
        .then_some((root.place, parameter.place))
}

struct Descriptor<'a> {
    root: PlaceId,   // Entry-block borrowed-view parameter place.
    header: BlockId, // Loop header whose structural parameter was eliminated.
    parameter: &'a StructuralParameterDeclaration, // Original loop-header parameter declaration.
}

impl Descriptor<'_> {
    fn tracks(&self, place: PlaceId) -> bool {
        place == self.root || place == self.parameter.place
    }

    fn transfer(&self, entry: bool, argument: &StructuralArgument) -> bool {
        argument.place
            == if entry {
                self.root
            } else {
                self.parameter.place
            }
            && argument.path.is_empty()
            && argument.access == self.parameter.access
    }

    fn preserved(&self, machine: &TerminalMachine, function: &LegalizedScalarFunction) -> bool {
        if self.header == machine.entry {
            return false;
        }
        let mut established = false;
        for block in &machine.blocks {
            let Some(lowered) = function.block(block.id) else {
                return false;
            };
            if block.id == self.header {
                if !lowered.structural_parameters.is_empty() {
                    return false;
                }
            } else if lowered.structural_parameters.as_ref()
                != block.structural_parameters.as_slice()
            {
                return false;
            }
            for operation in &block.operations {
                if operation
                    .result
                    .as_structural()
                    .is_some_and(|output| self.tracks(output.place))
                {
                    return false;
                }
                let mut touches = false;
                operation.kind.visit_storage_uses_with_arguments(
                    |_| true,
                    |storage, _| {
                        let root = match storage {
                            StructuralStorageUse::Place(place) => place,
                            StructuralStorageUse::Projection(projection) => projection.root,
                            StructuralStorageUse::Element { descriptor, .. } => descriptor.root,
                            StructuralStorageUse::Canonical { root, .. }
                            | StructuralStorageUse::ObservedField { root, .. } => root,
                            StructuralStorageUse::Type(_) => return,
                        };
                        touches |= self.tracks(root);
                    },
                );
                // Only whole-view length/read/write operations preserve descriptor
                // identity; any projection, re-establishment, or escape could alter it.
                if touches
                    && !matches!(&operation.kind,
                        OperationKind::ByteSequenceLength {source} | OperationKind::ByteSequenceRead {source,..} | OperationKind::ByteSequenceWrite {destination:source,..} if source.path.is_empty()
                    )
                {
                    return false;
                }
            }
            let entry = block.id == machine.entry;
            let incoming = block
                .terminator
                .successor_target_iter()
                .any(|target| target == self.header);
            let selected_incoming = match &lowered.terminator {
                Exit::Jump { successor, .. } => successor.target == self.header,
                Exit::Conditional {
                    when_true,
                    when_false,
                    ..
                } => when_true.target == self.header || when_false.target == self.header,
                Exit::StructuralCase { cases, .. } => {
                    cases.iter().any(|case| case.target == self.header)
                }
                Exit::EliminateEmpty { .. }
                | Exit::InvokeNoNormal { .. }
                | Exit::ExternalCompletion { .. }
                | Exit::Crash { .. }
                | Exit::PrivilegeExit { .. }
                | Exit::Return(_)
                | Exit::ReturnCleanup { .. } => false,
            };
            if incoming != selected_incoming {
                return false;
            }
            if !incoming {
                if block
                    .terminator
                    .storage_uses()
                    .iter()
                    .any(|usage| self.tracks(usage.root))
                {
                    return false;
                }
                continue;
            }
            let Terminator::Jump {
                edge,
                structural_arguments,
                cleanup_actions,
                ..
            } = &block.terminator
            else {
                return false;
            };
            let Exit::Jump { successor, .. } = &lowered.terminator else {
                return false;
            };
            if !cleanup_actions.is_empty()
                || !successor.cleanup_calls.is_empty()
                || successor.edge != *edge
                || !successor.structural_bindings.is_empty()
            {
                return false;
            }
            let [argument] = structural_arguments.as_slice() else {
                return false;
            };
            if !self.transfer(entry, argument) {
                return false;
            }
            established |= entry;
        }
        established
    }
}

#[test]
fn eliminated_slice_parameter_requires_matching_original_and_lowered_edges() {
    use calling_conventions::{CallSignature, CallingPolicy, evaluate_call_plan};
    use legalized_operations::LegalizedScalarInstructionKind as Instruction;
    use legalized_operations::{
        LegalizedScalarBlock, LegalizedScalarInstruction, LegalizedScalarSuccessor,
        LegalizedValueDefinition,
    };
    use operation_evidence::provenance::{EffectLink, ValueDefinitionSite};
    use semantic_vocabulary::{
        ClosedIntegerType, ClosedScalarType, EdgeId, IntegerSign, OperationId, StructuralTypeId,
    };
    use terminal_psi::{
        Block, Operation, OperationResult, StructuralMultiplicity, StructuralPathSegment,
        StructuralTypeDeclaration, TerminalIdentityIndex, ValueDeclaration,
    };
    use terminal_psi::{ByteSequenceCarrier, StructuralTypeShape};

    let (mut module, machine, _, _, _) = super::tests::sample_terminal_module_with_contract();
    let scalar_type =
        ClosedScalarType::Integer(ClosedIntegerType::new(IntegerSign::Unsigned, 64).unwrap());
    let parameter = |number| StructuralParameterDeclaration {
        place: PlaceId::new(number).unwrap(),
        position: 0,
        structural_type: StructuralTypeId::new(1).unwrap(),
        multiplicity: StructuralMultiplicity::Unrestricted,
        access: StructuralAccess::MutableBorrow,
        qualifications: vec![],
        projected_qualifications: vec![],
        additional_input_qualifications: vec![],
    };
    let root = parameter(1);
    let header = BlockId::new(2).unwrap();
    module
        .types
        .structural_types
        .push(StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: root.structural_type,
            identity: TerminalIdentityIndex(0),
            owns_linear_claim: false,
            multiplicity: root.multiplicity,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            requires: vec![],
            scalar_restriction: None,
            shape: StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView {
                access: Some(root.access),
            }),
        });
    let body = &mut module.machines[0];
    body.contract.structural_parameters = vec![root.clone()];
    body.blocks.clear();
    let mut function = LegalizedScalarFunction {
        machine,
        attachment: None,
        provenance: Default::default(),
        call_plan: evaluate_call_plan(
            CallingPolicy::MicrosoftX64,
            &CallSignature {
                parameters: vec![],
                result: None,
            },
        )
        .unwrap(),
        parameters: vec![],
        structural: None,
        entry_block: body.entry,
        blocks: vec![],
    };
    let value = |number| ValueId::new(number + 3).unwrap();
    let read = |place| StructuralArgument {
        place,
        path: vec![],
        access: StructuralAccess::SharedBorrow,
    };
    for number in [1_u64, 2] {
        let id = BlockId::new(number).unwrap();
        let edge = EdgeId::new(number).unwrap();
        let operation = OperationId::new(number).unwrap();
        let place = parameter(number).place;
        let mut original = Block::plain(
            id,
            vec![],
            Terminator::Jump {
                edge,
                target: header,
                arguments: vec![],
                erased_arguments: vec![],
                erased_proof_arguments: vec![],
                structural_arguments: vec![StructuralArgument {
                    place,
                    path: vec![],
                    access: root.access,
                }],
                cleanup_actions: vec![],
            },
        );
        if id == header {
            original.structural_parameters.push(parameter(number));
        }
        original.operations.push(Operation {
            static_reach_binding: None,
            required_contract: None,
            suspension_crossing: None,
            id: operation,
            result: OperationResult::Scalar(ValueDeclaration {
                id: value(number),
                scalar_type: scalar_type.as_checking(),
                qualifications: Default::default(),
            }),
            kind: OperationKind::ByteSequenceLength {
                source: read(place),
            },
        });
        body.blocks.push(original);
        let effect = || EffectLink {
            input: 0,
            output: 0,
        };
        function.blocks.push(LegalizedScalarBlock {
            id,
            parameters: vec![],
            structural_parameters: Default::default(),
            instructions: vec![LegalizedScalarInstruction {
                operation,
                result: Some(LegalizedValueDefinition {
                    value: value(number),
                    scalar_type,
                    definition_site: ValueDefinitionSite::Node { block: id, node: 0 },
                }),
                kind: Instruction::ByteSequenceLength {
                    source: read(root.place),
                    indices: vec![],
                    length_byte_offset: 8,
                },
                work: vec![],
                effect: effect(),
                ownership: vec![],
            }],
            terminator: Exit::Jump {
                successor: LegalizedScalarSuccessor {
                    edge,
                    target: header,
                    bindings: vec![],
                    structural_bindings: vec![],
                    work: vec![],
                    cleanup_calls: vec![],
                },
                effect: effect(),
                ownership: vec![],
            },
        });
    }
    let bindings = |original: &TerminalModule, lowered: &LegalizedScalarFunction| {
        let mut inputs = vec![];
        collect(original, lowered, std::iter::once(&root), &mut inputs);
        inputs
    };
    assert_eq!(
        bindings(&module, &function),
        [(machine, value(2), value(1))]
    );
    let mut direct = module.clone();
    let OperationKind::ByteSequenceLength { source } =
        &mut direct.machines[0].blocks[1].operations[0].kind
    else {
        unreachable!()
    };
    source.place = root.place;
    assert_eq!(
        bindings(&direct, &function),
        [(machine, value(2), value(1))]
    );
    for index in [0, 1] {
        let mut changed = module.clone();
        let OperationKind::ByteSequenceLength { source } =
            &mut changed.machines[0].blocks[index].operations[0].kind
        else {
            unreachable!()
        };
        source.place = parameter(3).place;
        assert!(bindings(&changed, &function).is_empty());
        let mut changed = function.clone();
        changed.blocks[index].instructions[0].operation = OperationId::new(99).unwrap();
        assert!(bindings(&module, &changed).is_empty());
    }
    let mut changed = module.clone();
    changed.machines[0].blocks[1].structural_parameters[0].multiplicity =
        StructuralMultiplicity::Linear;
    assert!(
        bindings(&changed, &function).is_empty(),
        "changed loop multiplicity"
    );
    let mut changed = module.clone();
    changed.machines[0].blocks[1].structural_parameters[0]
        .qualifications
        .push(semantic_vocabulary::StructuralDomainId::new(1).unwrap());
    assert!(
        bindings(&changed, &function).is_empty(),
        "changed loop qualification"
    );
    for index in [0, 1] {
        for mutation in 0..3 {
            let mut changed = module.clone();
            let Terminator::Jump {
                structural_arguments,
                ..
            } = &mut changed.machines[0].blocks[index].terminator
            else {
                unreachable!()
            };
            let argument = &mut structural_arguments[0];
            match mutation {
                0 => argument.place = parameter(3).place,
                1 => argument.path.push(StructuralPathSegment::FixedIndex(0)),
                _ => argument.access = StructuralAccess::SharedBorrow,
            }
            assert!(bindings(&changed, &function).is_empty());
        }
    }
    for mutation in 0..4 {
        let mut changed = function.clone();
        let block = &mut changed.blocks[1];
        let Instruction::ByteSequenceLength {
            source,
            length_byte_offset,
            ..
        } = &mut block.instructions[0].kind
        else {
            unreachable!()
        };
        match mutation {
            0 => source.place = parameter(2).place,
            1 => *length_byte_offset = 0,
            2 => source.path.push(StructuralPathSegment::FixedIndex(0)),
            _ => {
                let Exit::Jump { successor, .. } = &mut block.terminator else {
                    unreachable!()
                };
                successor.target = changed.entry_block;
            }
        }
        assert!(bindings(&module, &changed).is_empty());
    }
    for block in &mut function.blocks {
        let Instruction::ByteSequenceLength {
            length_byte_offset, ..
        } = &mut block.instructions[0].kind
        else {
            unreachable!()
        };
        *length_byte_offset = 0;
    }
    assert!(
        bindings(&module, &function).is_empty(),
        "both reads used the pointer word as a length"
    );
}

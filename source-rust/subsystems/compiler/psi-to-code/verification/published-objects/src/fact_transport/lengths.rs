// Verifies that whole-view byte and element length reuse across blocks (including eliminated loop parameters) preserves the original descriptor identity.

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
    let sources = LengthSources {
        module,
        machine,
        function,
        descriptor: std::cell::OnceCell::new(),
    };
    let mut lengths = Vec::new();
    for (position, instruction) in entry.instructions.iter().enumerate() {
        let Some((place, value)) = sources.read(entry.id, position, instruction) else {
            continue;
        };
        if !lengths.iter().any(|&(previous, _)| previous == place)
            && machine.structural_parameters.iter().any(|root| {
                root.place == place
                    && parameters.clone().any(|lowered| lowered == root)
                    && root.is_unqualified_root()
                    && matches!(
                        root.access,
                        StructuralAccess::SharedBorrow | StructuralAccess::MutableBorrow
                    )
            })
        {
            lengths.push((place, value));
        }
    }
    if lengths.is_empty() {
        return;
    }
    super::sort_if_needed(&mut lengths);
    for block in &function.blocks {
        if block.id == entry.id {
            continue;
        }
        let reads = block
            .instructions
            .iter()
            .enumerate()
            .filter_map(|(position, instruction)| sources.read(block.id, position, instruction));
        super::record_parameter_lengths(machine.id, &lengths, reads, forwarded);
    }
}

struct LengthSources<'body> {
    module: &'body TerminalModule,
    machine: &'body TerminalMachine,
    function: &'body LegalizedScalarFunction,
    descriptor: std::cell::OnceCell<Option<Descriptor<'body>>>,
}

impl LengthSources<'_> {
    fn read(
        &self,
        block: BlockId,
        position: usize,
        instruction: &LegalizedScalarInstruction,
    ) -> Option<(PlaceId, ValueId)> {
        use legalized_operations::LegalizedScalarInstructionKind as Instruction;
        let elements = matches!(instruction.kind, Instruction::ElementViewLength { .. });
        let (observed, value) = if elements {
            super::entry_lengths::observed_length(instruction, true)?
        } else {
            super::whole_byte_length(instruction)?
        };
        let operations = &self.machine.block(&block)?.operations;
        let index = operations
            .iter()
            .position(|row| row.id == instruction.operation)?;
        let operation = &operations[index];
        let original = match (&operation.kind, elements) {
            (OperationKind::ByteSequenceLength { source }, false)
            | (OperationKind::ElementViewLength { source }, true) => source,
            _ => return None,
        };
        let expected = operation.result.as_scalar()?;
        if !original.path.is_empty()
            || original.access != StructuralAccess::SharedBorrow
            || expected.id != value
            || expected.scalar_type != instruction.result?.scalar_type.as_checking()
        {
            return None;
        }

        let parameter = |place| {
            self.machine
                .structural_parameters
                .iter()
                .find(|root| root.place == place)
        };
        let root = if original.place == observed
            && let Some(root) = parameter(observed)
        {
            root
        } else {
            if block == self.function.entry_block {
                return None;
            }
            let descriptor = self
                .descriptor
                .get_or_init(|| eliminated(self.machine, self.function))
                .as_ref()?;
            if original.place == observed {
                // A copied descriptor must precede this read in both programs.
                let prior = &self.function.block(block)?.instructions[..position];
                if !operations[..index]
                    .iter()
                    .any(|row| descriptor.shared_copy(row, prior) == Some(observed))
                {
                    return None;
                }
            } else if descriptor.root != observed || descriptor.parameter.place != original.place {
                return None;
            }
            parameter(descriptor.root)?
        };
        let shape = &self.module.structural_type(root.structural_type)?.shape;
        if elements {
            super::entry_lengths::matching_length(shape, instruction)?;
        } else if !shape.is_borrowed_view_byte_sequence() {
            return None;
        }
        Some((root.place, value))
    }
}

fn eliminated<'body>(
    machine: &'body TerminalMachine,
    function: &LegalizedScalarFunction,
) -> Option<Descriptor<'body>> {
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
        .then_some(descriptor)
}

struct Descriptor<'a> {
    root: PlaceId,   // Entry-block borrowed-view parameter place.
    header: BlockId, // Loop header whose structural parameter was eliminated.
    parameter: &'a StructuralParameterDeclaration, // Original loop-header parameter declaration.
}

impl Descriptor<'_> {
    // Tail calls may pass a fresh shared descriptor and retire its home on
    // the backedge. Prove the copy in both representations before following it.
    fn shared_copy(
        &self,
        operation: &terminal_psi::Operation,
        instructions: &[LegalizedScalarInstruction],
    ) -> Option<PlaceId> {
        use abstract_operations::StructuralCopyPath;
        use legalized_operations::LegalizedScalarInstructionKind as Instruction;
        let OperationKind::StructuralLeafCopy { source, path } = &operation.kind else {
            return None;
        };
        let output = operation.result.as_structural()?;
        if self.parameter.access != StructuralAccess::SharedBorrow
            || *source != self.parameter.place
            || !path.is_empty()
            || self.tracks(output.place)
            || output.structural_type != self.parameter.structural_type
            || output.multiplicity != self.parameter.multiplicity
            || !output.is_unrestricted_plain()
            || !output.additional_input_qualifications.is_empty()
            || !output.qualification_establishments.is_empty()
        {
            return None;
        }
        let mut rows = instructions
            .iter()
            .filter(|row| row.operation == operation.id);
        let (Some(row), None) = (rows.next(), rows.next()) else {
            return None;
        };
        let Instruction::StructuralLeafCopy {
            result,
            source,
            path: StructuralCopyPath::Ordinary(path),
            byte_offset: 0,
            shape,
            indices,
        } = &row.kind
        else {
            return None;
        };
        (row.result.is_none()
            && row.ownership.is_empty()
            && result == output
            && *source == self.root
            && path.is_empty()
            && indices.is_empty()
            && *shape == calling_conventions::ValueShape::integer(16, 8))
        .then_some(output.place)
    }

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
            let mut copy = None;
            for operation in &block.operations {
                if let Some(place) = self.shared_copy(operation, &lowered.instructions) {
                    if copy.replace(place).is_some() {
                        return false;
                    }
                    continue;
                }
                if operation
                    .result
                    .as_structural()
                    .is_some_and(|output| self.tracks(output.place) || Some(output.place) == copy)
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
                        touches |= self.tracks(root) || Some(root) == copy;
                    },
                );
                // Only whole-view length/read/write operations preserve descriptor
                // identity; any projection, re-establishment, or escape could alter it.
                if touches
                    && !matches!(&operation.kind,
                        OperationKind::ByteSequenceLength {source} | OperationKind::ByteSequenceRead {source,..} | OperationKind::ByteSequenceWrite {destination:source,..} if source.path.is_empty()
                    )
                    && !matches!(&operation.kind,
                        OperationKind::ElementViewLength { source } | OperationKind::ElementViewRead { source, .. }
                        if source.path.is_empty() && source.access == StructuralAccess::SharedBorrow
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
                if copy.is_some() {
                    return false;
                }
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
            if !successor.cleanup_calls.is_empty()
                || successor.edge != *edge
                || !successor.structural_bindings.is_empty()
            {
                return false;
            }
            let [argument] = structural_arguments.as_slice() else {
                return false;
            };
            if let Some(place) = copy {
                if entry
                    || argument.place != place
                    || !argument.path.is_empty()
                    || argument.access != StructuralAccess::SharedBorrow
                    || cleanup_actions.as_slice()
                        != [terminal_psi::TerminalAffineCleanupAction::RetireHome(place)]
                {
                    return false;
                }
            } else if !cleanup_actions.is_empty() || !self.transfer(entry, argument) {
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
    // Both representations must identify the same kind of descriptor read.
    let mut elements = module.clone();
    elements.types.structural_types.last_mut().unwrap().shape = StructuralTypeShape::ElementView {
        element: StructuralTypeId::new(2).unwrap(),
        access: None,
    };
    let mut lowered = function.clone();
    assert!(bindings(&elements, &lowered).is_empty());
    for (index, block) in elements.machines[0].blocks.iter_mut().enumerate() {
        block.operations[0].kind = OperationKind::ElementViewLength {
            source: read(parameter(index as u64 + 1).place),
        };
        lowered.blocks[index].instructions[0].kind = Instruction::ElementViewLength {
            source: read(root.place),
            indices: vec![],
            length_byte_offset: 8,
        };
    }
    assert_eq!(
        bindings(&elements, &lowered),
        [(machine, value(2), value(1))]
    );
    assert!(bindings(&elements, &function).is_empty());
    assert!(bindings(&module, &lowered).is_empty());
    for index in [0, 1] {
        let mut changed = lowered.clone();
        let Instruction::ElementViewLength {
            length_byte_offset, ..
        } = &mut changed.blocks[index].instructions[0].kind
        else {
            unreachable!()
        };
        *length_byte_offset = 0;
        assert!(bindings(&elements, &changed).is_empty());
        let mut changed = elements.clone();
        changed.machines[0].blocks[index].operations[0].kind = OperationKind::ByteSequenceLength {
            source: read(root.place),
        };
        assert!(bindings(&changed, &lowered).is_empty());
    }
    check_shared_backedge_copy(elements, lowered);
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

#[cfg(test)]
fn check_shared_backedge_copy(mut module: TerminalModule, mut function: LegalizedScalarFunction) {
    use legalized_operations::LegalizedScalarInstructionKind as Instruction;
    use semantic_vocabulary::OperationId;
    use terminal_psi::{OperationResult, StructuralOperationResult, TerminalAffineCleanupAction};

    let body = &mut module.machines[0];
    let shared = StructuralAccess::SharedBorrow;
    body.contract.structural_parameters[0].access = shared;
    let root = body.contract.structural_parameters[0].clone();
    let temporary = PlaceId::new(3).unwrap();
    for block in &mut body.blocks {
        let Terminator::Jump {
            structural_arguments,
            ..
        } = &mut block.terminator
        else {
            unreachable!()
        };
        structural_arguments[0].access = shared;
    }
    let header = &mut body.blocks[1];
    header.structural_parameters[0].access = shared;
    let Terminator::Jump {
        structural_arguments,
        cleanup_actions,
        ..
    } = &mut header.terminator
    else {
        unreachable!()
    };
    structural_arguments[0].place = temporary;
    cleanup_actions.push(TerminalAffineCleanupAction::RetireHome(temporary));
    let result = StructuralOperationResult {
        place: temporary,
        structural_type: root.structural_type,
        multiplicity: root.multiplicity,
        qualifications: vec![],
        projected_qualifications: vec![],
        additional_input_qualifications: vec![],
        qualification_establishments: vec![],
        claims: vec![],
    };
    let mut copy = header.operations[0].clone();
    copy.id = OperationId::new(3).unwrap();
    copy.result = OperationResult::Structural(Box::new(result.clone()));
    copy.kind = OperationKind::StructuralLeafCopy {
        source: header.structural_parameters[0].place,
        path: vec![],
    };
    let temporary_read = StructuralArgument {
        place: temporary,
        path: vec![],
        access: shared,
    };
    header.operations[0].kind = OperationKind::ElementViewLength {
        source: temporary_read.clone(),
    };
    let instructions = &mut function.blocks[1].instructions;
    let mut lowered_copy = instructions[0].clone();
    lowered_copy.operation = copy.id;
    lowered_copy.result = None;
    lowered_copy.kind = Instruction::StructuralLeafCopy {
        source: root.place,
        result,
        path: abstract_operations::StructuralCopyPath::Ordinary(vec![]),
        byte_offset: 0,
        shape: calling_conventions::ValueShape::integer(16, 8),
        indices: vec![],
    };
    instructions[0].kind = Instruction::ElementViewLength {
        source: temporary_read,
        indices: vec![],
        length_byte_offset: 8,
    };
    header.operations.insert(0, copy);
    instructions.insert(0, lowered_copy);

    let forwarded = |original: &TerminalModule, lowered: &LegalizedScalarFunction| {
        let mut inputs = vec![];
        collect(original, lowered, std::iter::once(&root), &mut inputs);
        inputs
    };
    assert_eq!(forwarded(&module, &function).len(), 1);
    for mutation in 0..4 {
        let mut changed = function.clone();
        let rows = &mut changed.blocks[1].instructions;
        let Instruction::StructuralLeafCopy {
            source,
            byte_offset,
            shape,
            ..
        } = &mut rows[0].kind
        else {
            unreachable!()
        };
        match mutation {
            0 => *source = temporary,
            1 => *byte_offset = 8,
            2 => shape.byte_size = 8,
            _ => rows.swap(0, 1),
        }
        assert!(forwarded(&module, &changed).is_empty());
    }
    let Terminator::Jump {
        cleanup_actions, ..
    } = &mut module.machines[0].blocks[1].terminator
    else {
        unreachable!()
    };
    cleanup_actions[0] = TerminalAffineCleanupAction::RetireHome(root.place);
    assert!(forwarded(&module, &function).is_empty());
}

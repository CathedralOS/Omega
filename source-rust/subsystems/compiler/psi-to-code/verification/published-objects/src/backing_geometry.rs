// Verifies that every access reference formed during Stage 04 target lowering lands on physical backing allocated by the selected program.

mod incoming_calls {
    mod source_sites {
        use abstract_operations::{AbstractOperation, AbstractOperationPlan};
        use semantic_vocabulary::{
            BoundaryMachineId, ExternalCompletionKind, InvocationSite, MachineId,
        };
        use terminal_psi::StructuralArgument;
        use terminal_semantics::descriptor_lifetimes::DescriptorPosition;

        #[derive(Clone, Copy)]
        pub(super) enum SourceCallTarget {
            Machine(MachineId),
            Boundary {
                boundary: BoundaryMachineId,
                kind: ExternalCompletionKind,
            },
        }
        pub(super) struct SourceSite<'a> {
            pub position: Result<DescriptorPosition, &'static str>,
            pub target: SourceCallTarget,
            pub arguments: &'a [StructuralArgument],
            pub cleanup: Option<&'a terminal_psi::OwnedCleanupInvocation>,
        }
        struct Row<'a> {
            caller: MachineId,
            site: InvocationSite,
            source: SourceSite<'a>,
        }
        pub(super) struct SourceSites<'a> {
            rows: Vec<Row<'a>>,
        }
        impl<'a> SourceSites<'a> {
            pub(super) fn new(source: &'a AbstractOperationPlan) -> Self {
                let mut rows = Vec::new();
                for body in &source.functions {
                    for block in &body.blocks {
                        for (offset, operation) in block.operations.iter().enumerate() {
                            for (edge, actions) in operation.cleanup_rosters() {
                                for (ordinal, action) in actions.iter().enumerate() {
                                    let terminal_psi::TerminalAffineCleanupAction::InvokeOwned(
                                        cleanup,
                                    ) = action
                                    else {
                                        continue;
                                    };
                                    let Ok(action_ordinal) = u32::try_from(ordinal) else {
                                        continue;
                                    };
                                    rows.push(Row {
                                        caller: body.machine,
                                        site: InvocationSite::Cleanup { edge, action_ordinal },
                                        source: SourceSite {
                                            position: u32::try_from(offset).map(|offset| (block.block, offset)).map_err(|_| "cleanup caller position exceeds descriptor range"),
                                            target: SourceCallTarget::Machine(cleanup.cleanup_machine),
                                            arguments: std::slice::from_ref(&cleanup.subject),
                                            cleanup: Some(cleanup),
                                        },
                                    });
                                }
                            }
                            let (site, target, arguments) = match operation {
                                AbstractOperation::InvokeNoNormal {
                                    psi_edge,
                                    callee,
                                    structural_arguments,
                                    ..
                                } => (
                                    InvocationSite::InvokeNoNormal(*psi_edge),
                                    SourceCallTarget::Machine(*callee),
                                    structural_arguments.as_slice(),
                                ),
                                AbstractOperation::ExternalCompletion {
                                    psi_edge,
                                    boundary,
                                    kind,
                                    structural_arguments,
                                    ..
                                } => (
                                    InvocationSite::ExternalCompletion(*psi_edge),
                                    SourceCallTarget::Boundary {
                                        boundary: *boundary,
                                        kind: *kind,
                                    },
                                    structural_arguments.as_slice(),
                                ),
                                AbstractOperation::EstablishActivationClaim { .. }
                                | AbstractOperation::ReleaseActivationClaim { .. }
                                | AbstractOperation::SplitActivationClaim { .. }
                                | AbstractOperation::MergeActivationClaim { .. }
                                | AbstractOperation::EstablishNativeCodeLayout { .. }
                                | AbstractOperation::MachineAddress { .. }
                                | AbstractOperation::ActivateTaskRegister { .. }
                                | AbstractOperation::ReloadSegmentDescriptors { .. }
                                | AbstractOperation::ReadSegmentSelector { .. }
                                | AbstractOperation::ReadTaskRegister { .. }
                                | AbstractOperation::GlobalDescriptorTable { .. }
                                | AbstractOperation::FxState { .. }
                                | AbstractOperation::ObserveStorageLocation { .. }
                                | AbstractOperation::EstablishScalarArray { .. }
                                | AbstractOperation::EstablishStructuralArray { .. }
                                | AbstractOperation::EstablishPrimitiveLocal { .. }
                                | AbstractOperation::PrimitiveLocalStore { .. }
                                | AbstractOperation::PrimitiveScalarRead { .. }
                                | AbstractOperation::StructuralCaseMembership { .. }
                                | AbstractOperation::ByteSequenceSubslice { .. }
                                | AbstractOperation::ByteSequenceRead { .. }
                                | AbstractOperation::ByteSequencePredicate { .. }
                                | AbstractOperation::ByteSequenceEqual { .. }
                                | AbstractOperation::ByteSequenceWrite { .. }
                                | AbstractOperation::StructuralByteSequenceFieldByteStore {
                                    ..
                                }
                                | AbstractOperation::ByteSequenceStore { .. }
                                | AbstractOperation::StructuralByteSequenceFieldStore { .. }
                                | AbstractOperation::StructuralByteViewFieldStore { .. }
                                | AbstractOperation::StructuralByteSequenceFieldRead { .. }
                                | AbstractOperation::StructuralByteSequenceFieldLength { .. }
                                | AbstractOperation::ByteSequenceLength { .. }
                                | AbstractOperation::EstablishElementView { .. }
                                | AbstractOperation::ElementViewLength { .. }
                                | AbstractOperation::ElementViewRead { .. }
                                | AbstractOperation::ElementViewWrite { .. }
                                | AbstractOperation::ElementViewSubslice { .. }
                                | AbstractOperation::ElementViewFixedArray { .. }
                                | AbstractOperation::WriteOnlyPrimitiveStore { .. }
                                | AbstractOperation::StructuralScalarFieldStore { .. }
                                | AbstractOperation::MoveStructuralField { .. }
                                | AbstractOperation::MoveStructuralValue { .. }
                                | AbstractOperation::DecomposeStructuralValue { .. }
                                | AbstractOperation::TransformContent { .. }
                                | AbstractOperation::PackedIntegerUnary { .. }
                                | AbstractOperation::PackedIntegerBinary { .. }
                                | AbstractOperation::PackedFloatUnary { .. }
                                | AbstractOperation::PackedFloatBinary { .. }
                                | AbstractOperation::PackedIntegerTernary { .. }
                                | AbstractOperation::PackedFloatTernary { .. }
                                | AbstractOperation::StructuralLeafCopy { .. }
                                | AbstractOperation::StoreStructuralField { .. }
                                | AbstractOperation::AtomicEvent { .. }
                                | AbstractOperation::EstablishCase { .. }
                                | AbstractOperation::EstablishByteSequenceConcatenation {
                                    ..
                                }
                                | AbstractOperation::EstablishByteSequenceLiteral { .. }
                                | AbstractOperation::EstablishTrivialAffineLocal { .. }
                                | AbstractOperation::EstablishZeroedStructural { .. }
                                | AbstractOperation::EstablishStructuralLocal { .. }
                                | AbstractOperation::EstablishRecord { .. }
                                | AbstractOperation::CallStructural { .. }
                                | AbstractOperation::SelectMachine { .. }
                                | AbstractOperation::BoundaryCall { .. }
                                | AbstractOperation::PortWrite { .. }
                                | AbstractOperation::RegisterAccess { .. }
                                | AbstractOperation::IntegerConstant { .. }
                                | AbstractOperation::WideIntegerConstant { .. }
                                | AbstractOperation::IeeeFloatConstant { .. }
                                | AbstractOperation::FloatResultPolicy { .. }
                                | AbstractOperation::NearestIeeeFloatFusedMultiplyAdd { .. }
                                | AbstractOperation::IeeeFloatCompare { .. }
                                | AbstractOperation::BooleanConstant { .. }
                                | AbstractOperation::StructuralScalarFieldRead { .. }
                                | AbstractOperation::BooleanNot { .. }
                                | AbstractOperation::BooleanEqual { .. }
                                | AbstractOperation::IntegerEqual { .. }
                                | AbstractOperation::IntegerLessThan { .. }
                                | AbstractOperation::IntegerLessOrEqual { .. }
                                | AbstractOperation::IntegerBitwiseNot { .. }
                                | AbstractOperation::IntegerBitOp { .. }
                                | AbstractOperation::IntegerWiden { .. }
                                | AbstractOperation::IntegerExactCast { .. }
                                | AbstractOperation::ScalarRepresentationView { .. }
                                | AbstractOperation::ScalarSelect { .. }
                                | AbstractOperation::ScalarClassify { .. }
                                | AbstractOperation::ScalarDeclassify { .. }
                                | AbstractOperation::IntegerBitwiseAnd { .. }
                                | AbstractOperation::IntegerBitwiseOr { .. }
                                | AbstractOperation::IntegerBitwiseXor { .. }
                                | AbstractOperation::IntegerShift { .. }
                                | AbstractOperation::IntegerArithmetic { .. }
                                | AbstractOperation::TrappingInteger { .. }
                                | AbstractOperation::Jump { .. }
                                | AbstractOperation::Conditional { .. }
                                | AbstractOperation::StructuralCase { .. }
                                | AbstractOperation::Return { .. }
                                | AbstractOperation::ReturnUnit { .. }
                                | AbstractOperation::ReturnStructural { .. }
                                | AbstractOperation::EstablishAccessReference { .. }
                                | AbstractOperation::BorrowAt { .. }
                                | AbstractOperation::UpgradeMutability { .. }
                                | AbstractOperation::EstablishReference { .. }
                                | AbstractOperation::ReleaseReference { .. }
                                | AbstractOperation::EliminateEmpty { .. }
                                | AbstractOperation::Crash { .. }
                                | AbstractOperation::PrivilegeExit { .. } => continue,
                            };
                            let position = u32::try_from(offset)
                                .map(|offset| (block.block, offset))
                                .map_err(|_| "terminal caller position exceeds descriptor range");
                            rows.push(Row {
                                caller: body.machine,
                                site,
                                source: SourceSite {
                                    position,
                                    target,
                                    arguments,
                                    cleanup: None,
                                },
                            });
                        }
                    }
                }
                if !rows.is_sorted_by_key(|row| (row.caller, row.site)) {
                    rows.sort_unstable_by_key(|row| (row.caller, row.site));
                }
                Self { rows }
            }
            pub(super) fn get(
                &self,
                caller: MachineId,
                site: InvocationSite,
            ) -> Result<&SourceSite<'a>, &'static str> {
                let key = (caller, site);
                let row = super::super::unique_sorted(
                    &self.rows,
                    key,
                    |row| (row.caller, row.site),
                    "terminal call has no unique abstract snapshot",
                )?;
                Ok(&row.source)
            }
        }
        #[cfg(test)]
        mod tests {
            use super::super::super::source_operation_position;
            use super::{SourceCallTarget, SourceSites};
            use abstract_operations::{
                AbstractBlock, AbstractFunction, AbstractFunctionResult, AbstractOperation,
                AbstractOperationPlan,
            };
            use semantic_vocabulary::{
                BlockId, BoundaryMachineId, EdgeId, ExternalCompletionKind, InvocationSite,
                MachineId, OperationId, PlaceId, ValueId,
            };
            use terminal_psi::{
                SemanticFingerprint, StructuralAccess, StructuralArgument, TerminalPsiIdentity,
                VocabularyMarker,
            };

            fn constant(id: u64) -> AbstractOperation {
                AbstractOperation::BooleanConstant {
                    result_type: semantic_vocabulary::ScalarType::BooleanBits(
                        semantic_vocabulary::BooleanWidth::BYTE,
                    ),
                    psi_operation: OperationId::new(id).unwrap(),
                    result: ValueId::new(id).unwrap(),
                    value: true,
                }
            }

            fn source() -> AbstractOperationPlan {
                let machine = MachineId::new(1).unwrap();
                let argument = StructuralArgument {
                    place: PlaceId::new(5).unwrap(),
                    access: StructuralAccess::SharedBorrow,
                    path: Vec::new().into(),
                };
                let block = |id, operations| AbstractBlock {
                    block: BlockId::new(id).unwrap(),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations,
                };
                AbstractOperationPlan {
                    psi: TerminalPsiIdentity {
                        vocabulary_marker: VocabularyMarker::CURRENT,
                        program_fingerprint: SemanticFingerprint::from_bytes([1; 32]),
                    },
                    entry: machine,
                    identities: Default::default(),
                    structural_types: Vec::new().into(),
                    boundary_machines: Vec::new(),
                    provider_candidates: Vec::new(),
                    callables: Default::default(),
                    proved_value_ranges: Default::default(),
                    functions: vec![AbstractFunction {
                        machine,
                        attachment: None,
                        entry: BlockId::new(10).unwrap(),
                        parameters: std::sync::Arc::from([]),
                        structural_parameters: std::sync::Arc::from([]),
                        result: AbstractFunctionResult::Unit,
                        entry_claims: std::sync::Arc::from([]),
                        block_entry_claims: std::sync::Arc::from([]),
                        published_service_ceiling: std::sync::Arc::from([]),
                        blocks: vec![
                            block(
                                10,
                                vec![
                                    constant(1),
                                    AbstractOperation::InvokeNoNormal {
                                        psi_edge: EdgeId::new(100).unwrap(),
                                        callee: MachineId::new(2).unwrap(),
                                        arguments: Vec::new(),
                                        structural_arguments: vec![argument.clone()],
                                        claim_transfers: Vec::new(),
                                        requirement_obligations: Vec::new(),
                                        crash_continuations: Vec::new(),
                                    },
                                ],
                            ),
                            block(
                                20,
                                vec![
                                    constant(2),
                                    constant(3),
                                    AbstractOperation::ExternalCompletion {
                                        psi_edge: EdgeId::new(101).unwrap(),
                                        boundary: BoundaryMachineId::new(3).unwrap(),
                                        kind: ExternalCompletionKind::ProcessExit,
                                        arguments: Vec::new(),
                                        structural_arguments: vec![argument],
                                        requirement_obligations: Vec::new(),
                                        frontier_lower_bound: Vec::new(),
                                    },
                                ],
                            ),
                        ],
                        place_facts: Default::default(),
                        inlined_origins: Default::default(),
                        secret_values: Default::default(),
                    }],
                }
            }

            #[test]
            fn source_sites_keep_block_local_positions_and_unique_invocations() {
                let mut source = source();
                let caller = source.entry;
                let invoke = InvocationSite::InvokeNoNormal(EdgeId::new(100).unwrap());
                let completion = InvocationSite::ExternalCompletion(EdgeId::new(101).unwrap());
                let sites = SourceSites::new(&source);
                let call = sites.get(caller, invoke).unwrap();
                assert_eq!(call.position, Ok((BlockId::new(10).unwrap(), 1)));
                assert!(
                    matches!(call.target, SourceCallTarget::Machine(machine) if machine == MachineId::new(2).unwrap())
                );
                let exit = sites.get(caller, completion).unwrap();
                assert_eq!(exit.position, Ok((BlockId::new(20).unwrap(), 2)));
                assert!(
                    matches!(exit.target, SourceCallTarget::Boundary { boundary, kind: ExternalCompletionKind::ProcessExit } if boundary == BoundaryMachineId::new(3).unwrap())
                );
                assert_eq!(call.arguments, exit.arguments);
                assert_eq!(call.arguments.len(), 1);
                assert!(sites.get(MachineId::new(9).unwrap(), invoke).is_err());
                assert!(
                    sites
                        .get(
                            caller,
                            InvocationSite::ExternalCompletion(EdgeId::new(100).unwrap())
                        )
                        .is_err()
                );

                let repeated = source.functions[0].blocks[0].operations[1].clone();
                source.functions[0].blocks[1].operations.push(repeated);
                let sites = SourceSites::new(&source);
                assert!(sites.get(caller, invoke).is_err());
                assert_eq!(
                    sites.get(caller, completion).unwrap().position,
                    Ok((BlockId::new(20).unwrap(), 2))
                );
                source.functions[0].blocks[1].operations.pop();
                source.functions[0].blocks[0].operations.pop();
                assert!(SourceSites::new(&source).get(caller, invoke).is_err());
            }

            #[test]
            fn cleanup_sites_keep_action_subjects_and_requirements() {
                use calling_conventions::{ValuePlacement, ValueShape};
                use semantic_vocabulary::{ObligationId, StructuralTypeId};
                use target_operations::{TargetStructuralArgument, TargetStructuralArgumentSource};
                use terminal_psi::{OwnedCleanupInvocation, TerminalAffineCleanupAction};
                let mut source = source();
                let caller = source.entry;
                let cleanup = |place, requirement| OwnedCleanupInvocation {
                    subject: StructuralArgument {
                        place: PlaceId::new(place).unwrap(),
                        access: StructuralAccess::Owned,
                        path: Vec::new().into(),
                    },
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    cleanup_machine: MachineId::new(2).unwrap(),
                    claim_transfers: vec![terminal_psi::ClaimTransfer {
                        claim: semantic_vocabulary::ClaimId::new(place).unwrap(),
                        argument_index: 0,
                        path: Vec::new().into(),
                    }],
                    requirement_obligations: vec![ObligationId::new(requirement).unwrap()],
                };
                let first = cleanup(5, 7);
                let second = cleanup(6, 8);
                for (block, edge, actions) in [
                    (
                        30,
                        102,
                        vec![
                            TerminalAffineCleanupAction::RetireHome(first.subject.place),
                            TerminalAffineCleanupAction::InvokeOwned(first.clone()),
                            TerminalAffineCleanupAction::InvokeOwned(second.clone()),
                        ],
                    ),
                    (
                        40,
                        103,
                        vec![TerminalAffineCleanupAction::InvokeOwned(first.clone())],
                    ),
                ] {
                    source.functions[0].blocks.push(AbstractBlock {
                        block: BlockId::new(block).unwrap(),
                        parameters: Vec::new(),
                        structural_parameters: Vec::new(),
                        operations: vec![AbstractOperation::ReturnUnit {
                            psi_edge: EdgeId::new(edge).unwrap(),
                            cleanup_actions: actions,
                        }],
                    });
                }
                {
                    let sites = SourceSites::new(&source);
                    for (edge, action_ordinal, expected) in
                        [(102, 1, &first), (102, 2, &second), (103, 0, &first)]
                    {
                        let site = sites
                            .get(
                                caller,
                                InvocationSite::Cleanup {
                                    edge: EdgeId::new(edge).unwrap(),
                                    action_ordinal,
                                },
                            )
                            .unwrap();
                        assert_eq!(site.cleanup, Some(expected));
                        assert_eq!(site.arguments, std::slice::from_ref(&expected.subject));
                        let placement = ValuePlacement {
                            shape: ValueShape::integer(8, 8),
                            locations: Vec::new(),
                        };
                        let target = TargetStructuralArgument {
                            derivation: target_operations::StructuralArgumentDerivation::Owned,
                            opened_referent: None,
                            place: expected.subject.place,
                            access: StructuralAccess::Owned,
                            path: Vec::new().into(),
                            root_structural_type: expected.structural_type,
                            structural_type: expected.structural_type,
                            shape: placement.shape,
                            source_byte_offset: 0,
                            fixed_array_length: None,
                            element_stride: None,
                            indices: Vec::new().into(),
                            source: TargetStructuralArgumentSource::Placement(placement.clone()),
                            destination: placement,
                        };
                        let check =
                            |callee,
                             target_arg: &[TargetStructuralArgument],
                             claims: &[terminal_psi::ClaimTransfer],
                             obligations: &[ObligationId]| {
                                super::super::cleanup_source_matches(
                                    site,
                                    callee,
                                    target_arg,
                                    claims,
                                    obligations,
                                )
                            };
                        assert!(check(
                            expected.cleanup_machine,
                            std::slice::from_ref(&target),
                            &expected.claim_transfers,
                            &expected.requirement_obligations
                        ));
                        assert!(!check(
                            expected.cleanup_machine,
                            std::slice::from_ref(&target),
                            &expected.claim_transfers,
                            &[ObligationId::new(99).unwrap()]
                        ));
                        assert!(!check(
                            expected.cleanup_machine,
                            std::slice::from_ref(&target),
                            &[],
                            &expected.requirement_obligations
                        ));
                        let mut changed = target.clone();
                        changed.place = PlaceId::new(99).unwrap();
                        assert!(!check(
                            expected.cleanup_machine,
                            &[changed],
                            &expected.claim_transfers,
                            &expected.requirement_obligations
                        ));
                        assert!(!check(
                            MachineId::new(9).unwrap(),
                            &[target],
                            &expected.claim_transfers,
                            &expected.requirement_obligations
                        ));
                    }
                    assert!(
                        sites
                            .get(
                                caller,
                                InvocationSite::Cleanup {
                                    edge: EdgeId::new(102).unwrap(),
                                    action_ordinal: 0
                                }
                            )
                            .is_err()
                    );
                    assert!(
                        sites
                            .get(
                                caller,
                                InvocationSite::InvokeNoNormal(EdgeId::new(102).unwrap())
                            )
                            .is_err()
                    );
                }
                let repeated = source.functions[0].blocks[2].operations[0].clone();
                source.functions[0].blocks[3].operations.push(repeated);
                assert!(
                    SourceSites::new(&source)
                        .get(
                            caller,
                            InvocationSite::Cleanup {
                                edge: EdgeId::new(102).unwrap(),
                                action_ordinal: 1
                            }
                        )
                        .is_err()
                );
            }

            #[test]
            fn source_operation_positions_reject_missing_and_duplicate_identities() {
                let mut source = source();
                let function = &mut source.functions[0];
                let id = OperationId::new(3).unwrap();
                assert_eq!(
                    source_operation_position(function, id),
                    Ok((BlockId::new(20).unwrap(), 1))
                );
                assert_eq!(
                    source_operation_position(function, OperationId::new(1).unwrap()),
                    Ok((BlockId::new(10).unwrap(), 0))
                );
                assert!(source_operation_position(function, OperationId::new(9).unwrap()).is_err());
                function.blocks[0].operations.push(constant(3));
                assert!(source_operation_position(function, id).is_err());
                function.blocks[0].operations.pop();
                function.blocks[1].operations[1] = constant(4);
                assert!(source_operation_position(function, id).is_err());
                assert_eq!(
                    source_operation_position(function, OperationId::new(4).unwrap()),
                    Ok((BlockId::new(20).unwrap(), 1))
                );
            }
            #[test]
            fn source_operation_index_matches_linear_lookup() {
                let mut source = source();
                let function = &mut source.functions[0];
                let index = super::super::super::SourceOperationIndex::new(function);
                for raw in [1u64, 2, 3, 9] {
                    let id = OperationId::new(raw).unwrap();
                    assert_eq!(
                        index.get(id).map(|(pos, _)| pos),
                        source_operation_position(function, id)
                    );
                }
                function.blocks[0].operations.push(constant(3));
                let dup_index = super::super::super::SourceOperationIndex::new(function);
                let id3 = OperationId::new(3).unwrap();
                assert_eq!(
                    dup_index.get(id3).map(|(pos, _)| pos),
                    source_operation_position(function, id3)
                );
                assert_eq!(
                    dup_index
                        .get(OperationId::new(1).unwrap())
                        .map(|(pos, _)| pos),
                    source_operation_position(function, OperationId::new(1).unwrap())
                );
            }
        }
    }

    use abstract_operations::AbstractOperationPlan;
    use semantic_vocabulary::{InvocationSite, MachineId};
    use source_sites::{SourceCallTarget, SourceSite, SourceSites};
    use target_operations::{
        CallSiteOwner, TargetControlTerminator, TargetOperationPlan, TargetUnitOperation,
    };
    use terminal_semantics::descriptor_lifetimes::{
        DescriptorContentsQuery, DescriptorLocation, DescriptorPosition, descriptor_location,
    };
    use terminal_semantics::descriptor_results::{
        DescriptorActualInputs, DescriptorAnalysis, DescriptorInvocation,
        DescriptorInvocationOwner, DescriptorMachine, DescriptorSourceOrigin,
        descriptor_contents_query, descriptor_machine,
    };

    struct CallerInvocationIndex<'a> {
        prepared: bool,
        entries: Vec<(
            DescriptorInvocationOwner,
            DescriptorPosition,
            &'a DescriptorInvocation,
        )>,
    }

    impl<'a> CallerInvocationIndex<'a> {
        fn new() -> Self {
            Self {
                prepared: false,
                entries: Vec::new(),
            }
        }

        fn reset(&mut self) {
            self.prepared = false;
            self.entries.clear();
        }

        fn lookup(
            &mut self,
            caller: Option<&'a DescriptorMachine>,
            owner: DescriptorInvocationOwner,
            callee: MachineId,
        ) -> Result<Inputs, &'static str> {
            let caller = caller.ok_or("selected caller has no reference-origin graph")?;
            if !self.prepared {
                self.entries.extend(
                    caller
                        .known_invocations()
                        .map(|(position, call)| (call.owner, *position, call)),
                );
                if !self
                    .entries
                    .is_sorted_by_key(|(entry_owner, _, _)| *entry_owner)
                {
                    self.entries
                        .sort_unstable_by_key(|(entry_owner, _, _)| *entry_owner);
                }
                self.prepared = true;
            }
            let (_, position, call) = super::unique_sorted(
                &self.entries,
                owner,
                |(entry_owner, _, _)| *entry_owner,
                "selected call has no unique reference-origin owner observation",
            )?;
            validate_invocation(*position, call, owner, callee)
        }
    }

    pub(super) struct IncomingCalls {
        rows: Vec<IncomingCall>,
    }
    struct IncomingCall {
        caller: MachineId,
        callee: MachineId,
        site: CallSiteOwner,
        inputs: Result<Inputs, &'static str>,
    }
    enum Inputs {
        Invocation {
            position: DescriptorPosition,
            owner: DescriptorInvocationOwner,
        },
        Entry {
            position: DescriptorPosition,
            arguments: Vec<Option<DescriptorLocation>>,
            contents: Vec<Option<DescriptorContentsQuery>>,
        },
    }
    impl IncomingCalls {
        pub(super) fn new(
            source: &AbstractOperationPlan,
            targeted: &TargetOperationPlan,
            graph: &[DescriptorMachine],
        ) -> Result<Self, &'static str> {
            if !source
                .functions
                .windows(2)
                .all(|pair| pair[0].machine < pair[1].machine)
            {
                return Err("abstract functions are not strictly sorted by machine");
            }
            let mut rows = Vec::new();
            let mut source_sites: Option<SourceSites<'_>> = None;
            let mut caller_invocations = CallerInvocationIndex::new();
            for caller in &targeted.functions {
                caller_invocations.reset();
                let mut cached_caller: Option<Option<&DescriptorMachine>> = None;
                let mut caller_descriptor = || -> Option<&DescriptorMachine> {
                    *cached_caller.get_or_insert_with(|| descriptor_machine(graph, caller.machine))
                };
                for operation in caller.graph.operations() {
                    match operation {
                        TargetUnitOperation::Call {
                            target,
                            psi_operation,
                            ..
                        } => {
                            let Some(callee) = target.machine() else {
                                continue;
                            };
                            let inputs = caller_invocations.lookup(
                                caller_descriptor(),
                                DescriptorInvocationOwner::Operation(*psi_operation),
                                callee,
                            );
                            rows.push(IncomingCall {
                                caller: caller.machine,
                                callee,
                                site: CallSiteOwner::Operation(*psi_operation),
                                inputs,
                            });
                        }
                        TargetUnitOperation::CleanupCall {
                            owner,
                            callee,
                            arguments,
                            claim_transfers,
                            requirement_obligations,
                            ..
                        } => {
                            let sites =
                                source_sites.get_or_insert_with(|| SourceSites::new(source));
                            let caller_graph = caller_descriptor();
                            let inputs = (|| {
                                let CallSiteOwner::CleanupAction {
                                    edge,
                                    action_ordinal,
                                } = *owner
                                else {
                                    return Err("cleanup target has no edge/action owner");
                                };
                                let site = sites.get(
                                    caller.machine,
                                    InvocationSite::Cleanup {
                                        edge,
                                        action_ordinal,
                                    },
                                )?;
                                if !cleanup_source_matches(
                                    site,
                                    *callee,
                                    arguments,
                                    claim_transfers,
                                    requirement_obligations,
                                ) {
                                    return Err(
                                        "cleanup target changes its original subject, callee, type or requirement evidence",
                                    );
                                }
                                let inputs = caller_invocations.lookup(
                                    caller_graph,
                                    DescriptorInvocationOwner::Cleanup {
                                        edge,
                                        action_ordinal,
                                    },
                                    *callee,
                                )?;
                                let Inputs::Invocation { position, .. } = &inputs else {
                                    return Err("cleanup lost its exact invocation observation");
                                };
                                if *position != site.position? {
                                    return Err(
                                        "cleanup source and descriptor owner positions disagree",
                                    );
                                }
                                Ok(inputs)
                            })();
                            rows.push(IncomingCall {
                                caller: caller.machine,
                                callee: *callee,
                                site: *owner,
                                inputs,
                            });
                        }
                        TargetUnitOperation::InstallStaticInterrupt {
                            psi_operation,
                            calls,
                            ..
                        } => {
                            for call in calls {
                                rows.push(IncomingCall {
                                    caller: caller.machine, callee: call.callee,
                                    site: CallSiteOwner::Installation { operation: *psi_operation, role: call.role },
                                    inputs: Err("installation helper arrival has no reconstructed backing observation"),
                                });
                            }
                        }
                        TargetUnitOperation::StaticInterrupt { .. }
                        | TargetUnitOperation::AccessLifecycle { .. }
                        | TargetUnitOperation::EstablishActivationClaim { .. }
                        | TargetUnitOperation::ReleaseActivationClaim { .. }
                        | TargetUnitOperation::SplitActivationClaim { .. }
                        | TargetUnitOperation::MergeActivationClaim { .. }
                        | TargetUnitOperation::CoreResidentStore { .. }
                        | TargetUnitOperation::CoreResidentLoad { .. }
                        | TargetUnitOperation::CoreResidentProject { .. }
                        | TargetUnitOperation::EstablishNativeCodeLayout { .. }
                        | TargetUnitOperation::AccessorScalarAccess { .. }
                        | TargetUnitOperation::AtomicFence { .. }
                        | TargetUnitOperation::SelectMachine { .. }
                        | TargetUnitOperation::FloatResultPolicy { .. }
                        | TargetUnitOperation::AtomicAccess { .. }
                        | TargetUnitOperation::IeeeFloatCompare { .. }
                        | TargetUnitOperation::ScalarRepresentationView { .. }
                        | TargetUnitOperation::ScalarSelect { .. }
                        | TargetUnitOperation::ScalarClassify { .. }
                        | TargetUnitOperation::ScalarDeclassify { .. }
                        | TargetUnitOperation::IeeeFloatClassify { .. }
                        | TargetUnitOperation::ProgramImageAddress { .. }
                        | TargetUnitOperation::MachineAddress { .. }
                        | TargetUnitOperation::NearestIeeeFloatArithmetic { .. }
                        | TargetUnitOperation::EstablishPrimitiveLocal { .. }
                        | TargetUnitOperation::PrimitiveLocalStore { .. }
                        | TargetUnitOperation::ObserveStorageLocation { .. }
                        | TargetUnitOperation::PrimitiveScalarRead { .. }
                        | TargetUnitOperation::StructuralCaseMembership { .. }
                        | TargetUnitOperation::StructuralScalarFieldRead { .. }
                        | TargetUnitOperation::StructuralLeafCopy { .. }
                        | TargetUnitOperation::StoreStructuralField { .. }
                        | TargetUnitOperation::StructuralByteSequenceFieldRead { .. }
                        | TargetUnitOperation::StructuralByteSequenceFieldLength { .. }
                        | TargetUnitOperation::ScalarDefinition { .. }
                        | TargetUnitOperation::ByteSequenceStore { .. }
                        | TargetUnitOperation::StructuralByteSequenceFieldStore { .. }
                        | TargetUnitOperation::StructuralByteViewFieldStore { .. }
                        | TargetUnitOperation::StructuralByteSequenceFieldByteStore { .. }
                        | TargetUnitOperation::ByteSequenceSubslice { .. }
                        | TargetUnitOperation::EstablishElementView { .. }
                        | TargetUnitOperation::ElementViewSubslice { .. }
                        | TargetUnitOperation::ByteSequenceWrite { .. }
                        | TargetUnitOperation::ElementViewWrite { .. }
                        | TargetUnitOperation::EstablishByteSequenceConcatenation { .. }
                        | TargetUnitOperation::EstablishByteSequenceLiteral { .. }
                        | TargetUnitOperation::IntegerConstant { .. }
                        | TargetUnitOperation::WideIntegerConstant { .. }
                        | TargetUnitOperation::BooleanConstant { .. }
                        | TargetUnitOperation::WriteOnlyPrimitiveStore { .. }
                        | TargetUnitOperation::StructuralScalarFieldStore { .. }
                        | TargetUnitOperation::IeeeFloatConstant { .. }
                        | TargetUnitOperation::DecomposeStructuralValue { .. }
                        | TargetUnitOperation::EstablishTrivialAffineLocal { .. }
                        | TargetUnitOperation::EstablishZeroedStructural { .. }
                        | TargetUnitOperation::EstablishStructuralLocal { .. }
                        | TargetUnitOperation::EstablishRecord { .. }
                        | TargetUnitOperation::EstablishAccessReference { .. }
                        | TargetUnitOperation::BorrowAt { .. }
                        | TargetUnitOperation::UpgradeMutability { .. }
                        | TargetUnitOperation::EstablishReference { .. }
                        | TargetUnitOperation::ElementViewFixedArray { .. }
                        | TargetUnitOperation::ReleaseReference { .. }
                        | TargetUnitOperation::PackedIntegerUnary { .. }
                        | TargetUnitOperation::PackedIntegerBinary { .. }
                        | TargetUnitOperation::PackedFloatUnary { .. }
                        | TargetUnitOperation::PackedFloatBinary { .. }
                        | TargetUnitOperation::PackedIntegerTernary { .. }
                        | TargetUnitOperation::PackedFloatTernary { .. }
                        | TargetUnitOperation::EstablishScalarArray { .. }
                        | TargetUnitOperation::EstablishStructuralArray { .. }
                        | TargetUnitOperation::EstablishCase { .. }
                        | TargetUnitOperation::NormalizedForeignCall { .. }
                        | TargetUnitOperation::PortWrite { .. }
                        | TargetUnitOperation::ActivateTaskRegister { .. }
                        | TargetUnitOperation::ReloadSegmentDescriptors { .. }
                        | TargetUnitOperation::ReadSegmentSelector { .. }
                        | TargetUnitOperation::ReadTaskRegister { .. }
                        | TargetUnitOperation::GlobalDescriptorTable { .. }
                        | TargetUnitOperation::FxState { .. }
                        | TargetUnitOperation::RegisterAccess { .. }
                        | TargetUnitOperation::BoundarySettlement { .. }
                        | TargetUnitOperation::Continue { .. }
                        | TargetUnitOperation::Return { .. } => {}
                    }
                }
                for block in caller.graph.blocks.iter() {
                    match &block.terminator {
                        TargetControlTerminator::InvokeNoNormal {
                            psi_edge,
                            callee,
                            arguments,
                            ..
                        } => {
                            let sites =
                                source_sites.get_or_insert_with(|| SourceSites::new(source));
                            let caller_graph = caller_descriptor();
                            let inputs = sites.get(caller.machine, InvocationSite::InvokeNoNormal(*psi_edge)).and_then(|site| {
                                if !matches!(site.target, SourceCallTarget::Machine(source_callee) if source_callee == *callee) {
                                    return Err("no-normal source and target callee disagree");
                                }
                                if site.arguments.len() != arguments.len() || site.arguments.iter().zip(arguments.iter()).any(|(source, target)| source.place != target.place || *source.path != *target.path || source.access != target.access) {
                                    return Err("no-normal source and target argument transport disagree");
                                }
                                entry(source, caller_graph, *callee, site)
                            });
                            rows.push(IncomingCall {
                                caller: caller.machine,
                                callee: *callee,
                                site: CallSiteOwner::InvokeNoNormal(*psi_edge),
                                inputs,
                            });
                        }
                        TargetControlTerminator::ExternalCompletion {
                            psi_edge,
                            boundary,
                            kind,
                            binding:
                                target_operations::ExternalCompletionBinding::Checked {
                                    callee,
                                    origin,
                                    ..
                                },
                            structural_arguments,
                            ..
                        } => {
                            let sites =
                                source_sites.get_or_insert_with(|| SourceSites::new(source));
                            let caller_graph = caller_descriptor();
                            let inputs = sites.get(caller.machine, InvocationSite::ExternalCompletion(*psi_edge)).and_then(|site| {
                                if !matches!(site.target, SourceCallTarget::Boundary { boundary: source_boundary, kind: source_kind } if source_boundary == *boundary && source_kind == *kind)
                                    || site.arguments != structural_arguments.as_ref()
                                    || !selected_origin(origin, *boundary, *callee)
                                {
                                    return Err("external completion differs from its selected source binding");
                                }
                                entry(source, caller_graph, *callee, site)
                            });
                            rows.push(IncomingCall {
                                caller: caller.machine,
                                callee: *callee,
                                site: CallSiteOwner::ExternalCompletion(*psi_edge),
                                inputs,
                            });
                        }
                        TargetControlTerminator::ExternalCompletion {
                            binding: target_operations::ExternalCompletionBinding::Boundary(_),
                            ..
                        }
                        | TargetControlTerminator::EliminateEmpty { .. }
                        | TargetControlTerminator::Crash { .. }
                        | TargetControlTerminator::PrivilegeExit { .. }
                        | TargetControlTerminator::ReturnStructural { .. }
                        | TargetControlTerminator::ReturnScalar { .. }
                        | TargetControlTerminator::StructuralCase { .. }
                        | TargetControlTerminator::Return { .. }
                        | TargetControlTerminator::Jump { .. }
                        | TargetControlTerminator::Conditional { .. } => {}
                    }
                }
            }
            if !rows.is_sorted_by_key(|row| (row.callee, row.caller, row.site)) {
                rows.sort_unstable_by_key(|row| (row.callee, row.caller, row.site));
            }
            Ok(Self { rows })
        }
        pub(super) fn range(&self, callee: MachineId) -> std::ops::Range<usize> {
            let start = self.rows.partition_point(|row| row.callee < callee);
            if self.rows.get(start).is_none_or(|row| row.callee != callee) {
                return start..start;
            }
            let end =
                start + 1 + self.rows[start + 1..].partition_point(|row| row.callee == callee);
            start..end
        }
        pub(super) fn substitute(
            &self,
            index: usize,
            analysis: &mut DescriptorAnalysis<'_>,
            origin: &DescriptorSourceOrigin,
        ) -> Result<(MachineId, Vec<DescriptorSourceOrigin>), &'static str> {
            let row = self
                .rows
                .get(index)
                .ok_or("incoming backing site is absent")?;
            let result = match row.inputs.as_ref().map_err(|reason| *reason)? {
                Inputs::Invocation { position, owner } => {
                    analysis.substitute_call_source_at(row.caller, *position, *owner, origin)
                }
                Inputs::Entry {
                    position,
                    arguments,
                    contents,
                } => analysis.substitute_input_source(
                    row.caller,
                    *position,
                    row.callee,
                    DescriptorActualInputs {
                        native_address_arguments: &[],
                        scalar_arguments: &[],
                        arguments,
                        argument_contents: contents,
                    },
                    origin,
                ),
            }
            .ok_or("call argument has no complete backing substitution")?;
            if result.is_empty() {
                return Err("call argument has no backing alternatives");
            }
            Ok((row.caller, result))
        }
    }
    fn cleanup_source_matches(
        site: &SourceSite<'_>,
        callee: MachineId,
        arguments: &[target_operations::TargetStructuralArgument],
        claims: &[terminal_psi::ClaimTransfer],
        requirements: &[semantic_vocabulary::ObligationId],
    ) -> bool {
        let Some(cleanup) = site.cleanup else {
            return false;
        };
        matches!(site.target, SourceCallTarget::Machine(machine) if machine == callee)
            && cleanup.cleanup_machine == callee
            && cleanup.subject.access == terminal_psi::StructuralAccess::Owned
            && cleanup.claim_transfers == claims
            && cleanup.requirement_obligations == requirements
            && arguments.len() == 1
            && arguments.iter().all(|actual| {
                actual.place == cleanup.subject.place
                    && actual.path.as_ref() == cleanup.subject.path.as_slice()
                    && actual.access == cleanup.subject.access
                    && actual.structural_type == cleanup.structural_type
            })
    }

    fn validate_invocation(
        position: DescriptorPosition,
        call: &DescriptorInvocation,
        owner: DescriptorInvocationOwner,
        callee: MachineId,
    ) -> Result<Inputs, &'static str> {
        if call.callee() != Some(callee) {
            return Err("selected target differs from the reference-origin call");
        }
        if matches!(owner, DescriptorInvocationOwner::Cleanup { .. })
            && (call.arguments.iter().any(Option::is_none)
                || call.argument_contents.iter().any(Option::is_none))
        {
            return Err(
                "selected cleanup has incomplete owned argument or contents correspondence",
            );
        }
        Ok(Inputs::Invocation { position, owner })
    }

    #[cfg(test)]
    fn invocation(
        caller: Option<&DescriptorMachine>,
        owner: DescriptorInvocationOwner,
        callee: MachineId,
    ) -> Result<Inputs, &'static str> {
        let caller = caller.ok_or("selected caller has no reference-origin graph")?;
        let mut calls = caller
            .known_invocations()
            .filter(|(_, call)| call.owner == owner);
        let (Some((position, call)), None) = (calls.next(), calls.next()) else {
            return Err("selected call has no unique reference-origin owner observation");
        };
        validate_invocation(*position, call, owner, callee)
    }

    fn selected_origin(
        origin: &target_operations::NativeCallOrigin,
        boundary: semantic_vocabulary::BoundaryMachineId,
        callee: MachineId,
    ) -> bool {
        match origin {
            target_operations::NativeCallOrigin::Authored => false,
            target_operations::NativeCallOrigin::InstalledProvider {
                boundary: actual,
                provider,
                ..
            } => {
                *actual == boundary && provider.boundary == boundary && provider.candidate == callee
            }
        }
    }
    fn entry(
        source: &AbstractOperationPlan,
        caller: Option<&DescriptorMachine>,
        callee: MachineId,
        site: &SourceSite<'_>,
    ) -> Result<Inputs, &'static str> {
        let declaration = source
            .functions
            .binary_search_by_key(&callee, |body| body.machine)
            .ok()
            .map(|index| &source.functions[index])
            .ok_or("terminal callee has no abstract declaration")?;
        if site.arguments.len() != declaration.structural_parameters.len() {
            return Err("terminal source and callee argument arity disagree");
        }
        let position = site.position?;
        let caller = caller.ok_or("terminal caller has no descriptor graph")?;
        if !caller.flow.contains_key(&position) {
            return Err("terminal call lost its current descriptor snapshot");
        }
        let mut locations = Vec::with_capacity(site.arguments.len());
        let mut contents = Vec::with_capacity(site.arguments.len());
        for actual in site.arguments {
            let root = caller
                .place_types
                .get(&actual.place)
                .copied()
                .ok_or("terminal actual has no declared structural type")?;
            locations.push(descriptor_location(
                source.structural_types.as_slice(),
                actual.place,
                root,
                &actual.path,
                None,
            ));
            contents.push(descriptor_contents_query(
                source.structural_types.as_slice(),
                actual.place,
                root,
                &actual.path,
                None,
            ));
        }
        Ok(Inputs::Entry {
            position,
            arguments: locations,
            contents,
        })
    }

    #[cfg(test)]
    mod invocation_index_tests {
        use super::{CallerInvocationIndex, Inputs, invocation};
        use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId};
        use terminal_semantics::descriptor_results::{
            DescriptorInvocation, DescriptorInvocationOwner, DescriptorInvocationTarget,
            DescriptorMachine, FlatIdMap, FlatIdSet, PrivateStorage,
        };

        fn empty_machine(id: u64) -> DescriptorMachine {
            DescriptorMachine {
                id: MachineId::new(id).unwrap(),
                returns: None,
                places: Vec::new(),
                place_types: FlatIdMap::new(),
                entry: (BlockId::new(1).unwrap(), 0),
                flow: Default::default(),
                case_constructors: Default::default(),
                zeroed_case_roots: FlatIdMap::new(),
                case_successors: Default::default(),
                originations: Default::default(),
                projections: FlatIdMap::new(),
                contents_queries: Default::default(),
                contents_transfers: Default::default(),
                payload_producers: FlatIdMap::new(),
                payload_entry_predicates: None,
                unsigned_index_literals: Vec::new(),
                payload_scalar_definitions: FlatIdMap::new(),
                payload_scalar_postconditions: Default::default(),
                payload_scalar_parameters: FlatIdMap::new(),
                scalar_payload_reads: Default::default(),
                payload_edge_predicates: Default::default(),
                payload_scalar_bindings: Default::default(),
                scalar_payload_writes: Default::default(),
                payload_invalidations: Default::default(),
                private_storage: PrivateStorage::default(),
                unresolved_contents_writes: FlatIdSet::new(),
                storage_derivations: FlatIdSet::new(),
                calls: FlatIdMap::new(),
                indexed_call_storage: FlatIdMap::new(),
                normal_exits: Vec::new(),
            }
        }

        fn call(
            owner: DescriptorInvocationOwner,
            callee: MachineId,
            incomplete_argument: bool,
        ) -> DescriptorInvocation {
            DescriptorInvocation {
                owner,
                target: DescriptorInvocationTarget::Machine(callee),
                native_address_arguments: Vec::new(),
                scalar_arguments: Vec::new(),
                arguments: if incomplete_argument {
                    vec![None]
                } else {
                    Vec::new()
                },
                argument_contents: Vec::new(),
                result: None,
            }
        }

        fn inputs_key(
            result: Result<Inputs, &'static str>,
        ) -> Result<((BlockId, u32), DescriptorInvocationOwner), &'static str> {
            result.map(|inputs| match inputs {
                Inputs::Invocation { position, owner } => (position, owner),
                Inputs::Entry { .. } => panic!("expected invocation inputs"),
            })
        }

        #[test]
        fn caller_invocation_index_matches_linear_lookup() {
            let mut machine = empty_machine(1);
            let callee_a = MachineId::new(10).unwrap();
            let callee_b = MachineId::new(20).unwrap();
            let op1 = DescriptorInvocationOwner::Operation(OperationId::new(1).unwrap());
            let op2 = DescriptorInvocationOwner::Operation(OperationId::new(2).unwrap());
            let op_dup = DescriptorInvocationOwner::Operation(OperationId::new(3).unwrap());
            let cleanup_ok = DescriptorInvocationOwner::Cleanup {
                edge: EdgeId::new(5).unwrap(),
                action_ordinal: 0,
            };
            let cleanup_bad = DescriptorInvocationOwner::Cleanup {
                edge: EdgeId::new(5).unwrap(),
                action_ordinal: 1,
            };
            let missing = DescriptorInvocationOwner::Operation(OperationId::new(99).unwrap());
            let block_1 = BlockId::new(1).unwrap();
            machine
                .calls
                .insert((block_1, 0), Some(vec![call(op2, callee_b, false)]));
            machine.calls.insert(
                (block_1, 1),
                Some(vec![
                    call(op1, callee_a, false),
                    call(cleanup_ok, callee_a, false),
                    call(cleanup_bad, callee_a, true),
                ]),
            );
            machine
                .calls
                .insert((block_1, 2), Some(vec![call(op_dup, callee_a, false)]));
            machine
                .calls
                .insert((block_1, 3), Some(vec![call(op_dup, callee_a, false)]));

            let mut index = CallerInvocationIndex::new();
            for (owner, callee) in [
                (op1, callee_a),
                (op1, callee_b),
                (op2, callee_b),
                (op_dup, callee_a),
                (cleanup_ok, callee_a),
                (cleanup_bad, callee_a),
                (missing, callee_a),
            ] {
                assert_eq!(
                    inputs_key(index.lookup(Some(&machine), owner, callee)),
                    inputs_key(invocation(Some(&machine), owner, callee)),
                    "mismatch for owner={owner:?} callee={callee:?}"
                );
            }
            index.reset();
            assert_eq!(
                inputs_key(index.lookup(None, op1, callee_a)),
                inputs_key(invocation(None, op1, callee_a))
            );
        }
    }
}

use abstract_operations::AbstractOperationPlan;
use semantic_vocabulary::{MachineId, PlaceId};
use terminal_psi::{AccessRamCorrespondence, StructuralAccess, StructuralArgument};
use terminal_semantics::descriptor_lifetimes::{
    descriptor_location, fixed_runtime_index_alternatives,
};
use terminal_semantics::descriptor_results::{
    DescriptorAnalysis, DescriptorCallOrigin, DescriptorDefinition, DescriptorMachine,
    DescriptorSourceOrigin, descriptor_machine,
};

fn unique_sorted<'a, T, K: Ord>(
    entries: &'a [T],
    key: K,
    key_of: impl Fn(&T) -> K,
    missing: &'static str,
) -> Result<&'a T, &'static str> {
    let start = entries.partition_point(|entry| key_of(entry) < key);
    let entry = entries
        .get(start)
        .filter(|entry| key_of(entry) == key)
        .ok_or(missing)?;
    if entries
        .get(start + 1)
        .is_some_and(|next| key_of(next) == key)
    {
        return Err(missing);
    }
    Ok(entry)
}

pub(crate) struct BackingGeometry<'a> {
    abstracted: &'a AbstractOperationPlan, // Stage 02 abstract program supplying source places and types.
    selected: &'a post_allocation_machine::PostAllocationMachineProgram, // Allocated local storage slots to check against.
    graph: &'a [DescriptorMachine], // Completed reference-origin graph (including resolved boundary calls).
    resident_views: Option<Vec<&'a terminal_psi::TerminalAccessViewPlan>>, // Lazy carrier-sorted index when >4 views.
    producer_machine: Option<MachineId>, // Machine currently cached in `producer_entries`.
    producer_entries: Vec<(
        PlaceId,
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
    )>, // Lazy place-sorted payload-producer index when >4 producers.
    analysis: DescriptorAnalysis<'a>,
    incoming: incoming_calls::IncomingCalls, // Caller->callee call sites sorted by `(callee, caller, site)`.
}

struct SourceOperationEntry<'a> {
    id: semantic_vocabulary::OperationId,
    position: Result<terminal_semantics::descriptor_lifetimes::DescriptorPosition, &'static str>,
    operation: &'a abstract_operations::AbstractOperation,
}

struct SourceOperationIndex<'a> {
    entries: Vec<SourceOperationEntry<'a>>,
}

impl<'a> SourceOperationIndex<'a> {
    fn new(source: &'a abstract_operations::AbstractFunction) -> Self {
        let mut entries = Vec::new();
        for block in &source.blocks {
            for (ordinal, row) in block.operations.iter().enumerate() {
                let Some(id) = row.psi_operation() else {
                    continue;
                };
                let position = u32::try_from(ordinal)
                    .map(|ordinal| (block.block, ordinal))
                    .map_err(|_| "source operation position exceeds descriptor range");
                entries.push(SourceOperationEntry {
                    id,
                    position,
                    operation: row,
                });
            }
        }
        if !entries.is_sorted_by_key(|entry| entry.id) {
            entries.sort_by_key(|entry| entry.id);
        }
        Self { entries }
    }

    fn get(
        &self,
        operation: semantic_vocabulary::OperationId,
    ) -> Result<
        (
            terminal_semantics::descriptor_lifetimes::DescriptorPosition,
            &'a abstract_operations::AbstractOperation,
        ),
        &'static str,
    > {
        let start = self.entries.partition_point(|entry| entry.id < operation);
        let first = self
            .entries
            .get(start)
            .filter(|entry| entry.id == operation)
            .ok_or("source operation has no pre-operation position")?;
        let position = first.position?;
        if let Some(second) = self
            .entries
            .get(start + 1)
            .filter(|entry| entry.id == operation)
        {
            let _ = second.position?;
            return Err("source operation has no unique pre-operation position");
        }
        Ok((position, first.operation))
    }
}

// Source operations keep their block-local identity through native realization.
// Duplicate identities cannot supply an arbitrary activation or formation position.
fn source_operation_entry(
    source: &abstract_operations::AbstractFunction,
    operation: semantic_vocabulary::OperationId,
) -> Result<
    (
        terminal_semantics::descriptor_lifetimes::DescriptorPosition,
        &abstract_operations::AbstractOperation,
    ),
    &'static str,
> {
    let mut found = None;
    for block in &source.blocks {
        for (ordinal, row) in block.operations.iter().enumerate() {
            if row.psi_operation() != Some(operation) {
                continue;
            }
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "source operation position exceeds descriptor range")?;
            if found.replace(((block.block, ordinal), row)).is_some() {
                return Err("source operation has no unique pre-operation position");
            }
        }
    }
    found.ok_or("source operation has no pre-operation position")
}

#[cfg(test)]
fn source_operation_position(
    source: &abstract_operations::AbstractFunction,
    operation: semantic_vocabulary::OperationId,
) -> Result<terminal_semantics::descriptor_lifetimes::DescriptorPosition, &'static str> {
    source_operation_entry(source, operation).map(|(position, _)| position)
}

fn find_unique_abstract_function(
    functions: &[abstract_operations::AbstractFunction],
    machine: MachineId,
) -> Option<&abstract_operations::AbstractFunction> {
    functions
        .binary_search_by_key(&machine, |row| row.machine)
        .ok()
        .map(|index| &functions[index])
}

pub(crate) fn record_selected_formation_calls(
    abstracted: &AbstractOperationPlan,
    targeted: &target_operations::TargetOperationPlan,
    graph: &mut [DescriptorMachine],
) -> Option<()> {
    use terminal_semantics::descriptor_results::{
        DescriptorInvocationOwner, DescriptorMachineSignature, DescriptorSlotKind,
        machine_invocation_for_signature,
    };
    if !graph.windows(2).all(|pair| pair[0].id < pair[1].id)
        || !abstracted
            .functions
            .windows(2)
            .all(|pair| pair[0].machine < pair[1].machine)
    {
        return None;
    }
    let mut known_owners: Vec<DescriptorInvocationOwner> = Vec::new();
    for (fn_index, function) in targeted.functions.iter().enumerate() {
        let mut cached_caller_index: Option<usize> = None;
        let mut cached_source: Option<&abstract_operations::AbstractFunction> = None;
        known_owners.clear();
        let mut known_owners_ready = false;
        let mut source_lookup_count: usize = 0;
        let mut source_ops: Option<SourceOperationIndex<'_>> = None;
        for operation in function.graph.operations() {
            let target_operations::TargetUnitOperation::Call {
                psi_operation,
                target: target_operations::AbstractCallTarget::Machine(callee),
                scalar_arguments: targeted_scalars,
                ..
            } = operation
            else {
                continue;
            };
            let caller_index = match cached_caller_index {
                Some(index) => index,
                None => {
                    let index = if graph
                        .get(fn_index)
                        .is_some_and(|row| row.id == function.machine)
                    {
                        fn_index
                    } else {
                        graph
                            .binary_search_by_key(&function.machine, |row| row.id)
                            .ok()?
                    };
                    cached_caller_index = Some(index);
                    index
                }
            };
            let caller = &mut graph[caller_index];
            if !known_owners_ready {
                known_owners.extend(caller.known_invocations().map(|(_, call)| call.owner));
                if !known_owners.is_sorted() {
                    known_owners.sort_unstable();
                }
                known_owners_ready = true;
            }
            let owner = DescriptorInvocationOwner::Operation(*psi_operation);
            let owner_insert_pos = match known_owners.binary_search(&owner) {
                Ok(_) => continue,
                Err(insert_position) => insert_position,
            };
            let source = match cached_source {
                Some(source) => source,
                None => {
                    let source = abstracted
                        .functions
                        .get(fn_index)
                        .filter(|row| row.machine == function.machine)
                        .or_else(|| {
                            find_unique_abstract_function(&abstracted.functions, function.machine)
                        })?;
                    cached_source = Some(source);
                    source
                }
            };
            // Avoid allocating a `SourceOperationIndex` for functions with a single
            // boundary call; build it lazily only if a second lookup is needed.
            let (position, source_op) = if let Some(index) = &source_ops {
                index.get(*psi_operation).ok()?
            } else if source_lookup_count == 0 {
                source_lookup_count = 1;
                source_operation_entry(source, *psi_operation).ok()?
            } else {
                let index = SourceOperationIndex::new(source);
                let entry = index.get(*psi_operation).ok()?;
                source_ops = Some(index);
                entry
            };
            let abstract_operations::AbstractOperation::BoundaryCall {
                arguments: scalars,
                structural_arguments: actuals,
                ..
            } = source_op
            else {
                continue;
            };
            let declaration = find_unique_abstract_function(&abstracted.functions, *callee)?;
            if scalars.len() != declaration.parameters.len()
                || scalars.len() != targeted_scalars.len()
            {
                return None;
            }
            let mut call = machine_invocation_for_signature(
                owner,
                abstracted.structural_types.as_slice(),
                DescriptorSlotKind::References,
                DescriptorMachineSignature {
                    machine: declaration.machine,
                    structural_parameters: &declaration.structural_parameters,
                    result: declaration.result.structural(),
                },
                actuals,
                None,
                actuals
                    .iter()
                    .map(|actual| caller.place_types.get(&actual.place).copied()),
            )?;
            call.scalar_arguments.reserve(declaration.parameters.len());
            for ((formal, actual), targeted) in declaration
                .parameters
                .iter()
                .zip(scalars)
                .zip(targeted_scalars.iter())
            {
                if targeted.source_value() != *actual
                    || targeted.scalar_type() != formal.scalar_type
                {
                    return None;
                }
                call.scalar_arguments.push((
                    formal.value,
                    semantic_vocabulary::ScalarTerm::value(*actual, formal.scalar_type),
                ));
            }
            if !call
                .scalar_arguments
                .is_sorted_by_key(|(formal, _)| *formal)
            {
                call.scalar_arguments
                    .sort_unstable_by_key(|(formal, _)| *formal);
            }
            if call
                .scalar_arguments
                .windows(2)
                .any(|rows| rows[0].0 == rows[1].0)
                || call.arguments.iter().any(Option::is_none)
                || call.argument_contents.iter().any(Option::is_none)
            {
                return None;
            }
            if let Some(row) = caller.calls.get_mut(&position) {
                if row.is_some() {
                    return None;
                }
                // Native selection has resolved this exact boundary invocation
                // to the checked machine above; source-only graphs retain None.
                *row = Some(vec![call]);
            } else {
                caller.insert_call(position, call)?;
            }
            known_owners.insert(owner_insert_pos, owner);
        }
    }
    Some(())
}

pub(crate) fn graph(source: &AbstractOperationPlan) -> Option<Vec<DescriptorMachine>> {
    optimization_unit_semantics::descriptor_results::abstract_reference_catalog_graph(
        &source.functions,
        &source.boundary_machines,
        source.structural_types.as_slice(),
        &source.callables,
    )
}

pub(crate) fn completed_graph(
    source: &AbstractOperationPlan,
    targeted: &target_operations::TargetOperationPlan,
) -> Option<Vec<DescriptorMachine>> {
    let mut graph = graph(source)?;
    record_selected_formation_calls(source, targeted, &mut graph)?;
    Some(graph)
}

impl<'a> BackingGeometry<'a> {
    pub(crate) fn new(
        abstracted: &'a AbstractOperationPlan,
        selected: &'a post_allocation_machine::PostAllocationMachineProgram,
        targeted: &'a target_operations::TargetOperationPlan,
        graph: &'a [DescriptorMachine],
    ) -> Result<Self, &'static str> {
        if !graph.iter().all(|machine| {
            machine
                .places
                .windows(2)
                .all(|pair| pair[0].place < pair[1].place)
        }) {
            return Err("reference-origin graph places are not strictly sorted by place");
        }
        let incoming = incoming_calls::IncomingCalls::new(abstracted, targeted, graph)?;
        Ok(Self {
            abstracted,
            selected,
            graph,
            resident_views: None,
            producer_machine: None,
            producer_entries: Vec::new(),
            incoming,
            analysis: DescriptorAnalysis::with_reference_slots(
                abstracted.structural_types.as_slice(),
                graph,
            ),
        })
    }

    fn unique_resident_view(
        &mut self,
        carrier: semantic_vocabulary::StructuralTypeId,
    ) -> Result<&'a terminal_psi::TerminalAccessViewPlan, &'static str> {
        let views = self.abstracted.structural_types.access_views();
        if views.len() <= 4 {
            let mut plans = views.iter().filter(|plan| plan.carrier == carrier);
            let (Some(plan), None) = (plans.next(), plans.next()) else {
                return Err("resident backing has no unique retained placement");
            };
            return Ok(plan);
        }
        let sorted = self.resident_views.get_or_insert_with(|| {
            let mut indexed: Vec<_> = views.iter().collect();
            if !indexed.is_sorted_by_key(|plan| plan.carrier) {
                indexed.sort_unstable_by_key(|plan| plan.carrier);
            }
            indexed
        });
        unique_sorted(
            sorted,
            carrier,
            |plan| plan.carrier,
            "resident backing has no unique retained placement",
        )
        .copied()
    }

    fn unique_payload_producer(
        &mut self,
        machine: MachineId,
        current: &DescriptorMachine,
        result: PlaceId,
    ) -> Result<terminal_semantics::descriptor_lifetimes::DescriptorPosition, &'static str> {
        if current.payload_producers.len() <= 4 {
            let mut positions = current
                .payload_producers
                .iter()
                .filter(|(_, place)| **place == result);
            let (Some((position, _)), None) = (positions.next(), positions.next()) else {
                return Err("formation has no unique reference-origin position");
            };
            return Ok(*position);
        }
        if self.producer_machine != Some(machine) {
            self.producer_entries.clear();
            self.producer_entries.extend(
                current
                    .payload_producers
                    .iter()
                    .map(|(position, place)| (*place, *position)),
            );
            if !self.producer_entries.is_sorted_by_key(|(place, _)| *place) {
                self.producer_entries
                    .sort_unstable_by_key(|(place, _)| *place);
            }
            self.producer_machine = Some(machine);
        }
        unique_sorted(
            &self.producer_entries,
            result,
            |(place, _)| *place,
            "formation has no unique reference-origin position",
        )
        .map(|&(_, position)| position)
    }

    pub(crate) fn proves(
        &mut self,
        machine: MachineId,
        result: PlaceId,
        source: &StructuralArgument,
        required: &abstract_operations::AccessReferenceBacking,
    ) -> Result<(), &'static str> {
        let required = match required {
            abstract_operations::AccessReferenceBacking::OrdinaryRam(required) => required,
            abstract_operations::AccessReferenceBacking::BorrowedExtent(_) => {
                return Err("borrowed extent requires a successful View lifecycle");
            }
            abstract_operations::AccessReferenceBacking::Resident(resident) => {
                let plan = self.unique_resident_view(resident.carrier)?;
                if plan.schema != resident.schema
                    || plan.placement.content_interpretation().commitment()
                        != resident.placement_commitment
                {
                    return Err("resident backing differs from its checked content interpretation");
                }
                return Ok(());
            }
        };
        let current = descriptor_machine(self.graph, machine)
            .ok_or("formation machine has no reference-origin graph")?;
        let position = self.unique_payload_producer(machine, current, result)?;
        let root = *current
            .place_types
            .get(&source.place)
            .ok_or("formation source has no retained declaration")?;
        let types = self.abstracted.structural_types.as_slice();
        // A final dereference selects the storage described by this
        // reference. Query the descriptor itself, not a descriptor nested
        // inside the presented record.
        let path = source
            .path
            .strip_suffix(&[terminal_psi::StructuralPathSegment::Referent])
            .unwrap_or(&source.path);
        let locations = fixed_runtime_index_alternatives(types, source.place, root, path)
            .or_else(|| {
                descriptor_location(types, source.place, root, path, None)
                    .map(|location| vec![location])
            })
            .ok_or("formation source has no exact storage locations")?;
        let mut pending = Vec::new();
        let mut verified = Vec::new();
        for location in locations {
            let alternatives = self
                .analysis
                .symbolic_source_origins(machine, position, &location)
                .ok_or("formation source has no complete current backing origins")?;
            if alternatives.is_empty() {
                return Err("formation source has no backing alternatives");
            }
            for origin in alternatives {
                pending.clear();
                self.check_origin(machine, &origin, required, &mut pending, &mut verified)?;
            }
        }
        Ok(())
    }

    fn check_origin(
        &mut self,
        machine: MachineId,
        origin: &DescriptorSourceOrigin,
        required: &AccessRamCorrespondence,
        pending: &mut Vec<(MachineId, DescriptorSourceOrigin)>,
        verified: &mut Vec<(MachineId, DescriptorSourceOrigin)>,
    ) -> Result<(), &'static str> {
        // Track active recursion in `pending` to reject cyclic caller equations,
        // and memoize proven `(machine, origin)` pairs in sorted `verified`.
        if pending.iter().any(|(pending_machine, pending_origin)| {
            *pending_machine == machine && pending_origin == origin
        }) {
            return Err("backing caller equation is cyclic");
        }
        if verified
            .binary_search_by(|(verified_machine, verified_origin)| {
                verified_machine
                    .cmp(&machine)
                    .then_with(|| verified_origin.cmp(origin))
            })
            .is_ok()
        {
            return Ok(());
        }
        let (source, incoming_contents) = match origin {
            DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { source, .. }) => {
                (*source, false)
            }
            DescriptorSourceOrigin::IncomingSlot(location) => (location.root, true),
            DescriptorSourceOrigin::IncomingContents { query, .. } => (query.root, true),
            DescriptorSourceOrigin::OwnerBacking(_)
            | DescriptorSourceOrigin::Provider(_)
            | DescriptorSourceOrigin::Backing(
                DescriptorCallOrigin::Invocation { .. }
                | DescriptorCallOrigin::AccessFormation { .. }
                | DescriptorCallOrigin::NativeAddress { .. }
                | DescriptorCallOrigin::Empty
                | DescriptorCallOrigin::Literal { .. },
            ) => return Err("backing provenance has no allocation geometry guarantee"),
        };
        let current = descriptor_machine(self.graph, machine)
            .ok_or("backing machine is absent from the reference-origin graph")?;
        let place_row = current
            .places
            .binary_search_by_key(&source, |row| row.place)
            .ok()
            .map(|index| &current.places[index])
            .ok_or("backing place is absent from the reference-origin graph")?;
        let definition = &place_row.definition;
        if matches!(definition, DescriptorDefinition::Parameter { access, .. }
            if incoming_contents || *access != StructuralAccess::Owned)
        {
            if machine == self.abstracted.entry {
                return Err("entry input has no closed physical backing supply");
            }
            pending.push((machine, origin.clone()));
            let mut incoming = false;
            for index in self.incoming.range(machine) {
                let (caller, alternatives) =
                    self.incoming
                        .substitute(index, &mut self.analysis, origin)?;
                incoming = true;
                for alternative in alternatives {
                    self.check_origin(caller, &alternative, required, pending, verified)?;
                }
            }
            pending.pop();
            return if incoming {
                if let Err(slot) =
                    verified.binary_search_by(|(verified_machine, verified_origin)| {
                        verified_machine
                            .cmp(&machine)
                            .then_with(|| verified_origin.cmp(origin))
                    })
                {
                    verified.insert(slot, (machine, origin.clone()));
                }
                Ok(())
            } else {
                Err("borrowed formal has no closed incoming callers")
            };
        }
        let DescriptorSourceOrigin::Backing(DescriptorCallOrigin::Argument { projection, .. }) =
            origin
        else {
            return Err("incoming contents did not resolve to an actual backing");
        };
        let root = *current
            .place_types
            .get(&source)
            .ok_or("allocation origin has no retained root declaration")?;
        let types = self.abstracted.structural_types.as_slice();
        let steps = projection
            .captured_element_bound_path(|position| current.flow.get(&position).is_some())
            .ok_or("backing projection has no bounded physical address")?;
        // The checked selector lies in the supplying array. Bound the first and
        // last possible locations and check the stride at each variable index.
        // All positions have the same schema, including a final checked recast.
        let mut path = Vec::with_capacity(steps.len());
        let mut last = Vec::with_capacity(steps.len());
        let modulus = required.required_base.modulus();
        let mut steps_iter = steps.into_iter();
        while let Some(step) = steps_iter.next() {
            use terminal_psi::{ReferenceOriginProjection, StructuralPathSegment};
            match step {
                ReferenceOriginProjection::Exact(segment) => {
                    path.push(segment.clone());
                    last.push(segment);
                }
                ReferenceOriginProjection::Element => {
                    let array =
                        terminal_semantics::runtime_structural_path_tip(types.iter(), root, &path)
                            .ok_or("indexed backing has no array declaration")?;
                    let terminal_psi::StructuralTypeShape::FixedArray { element, length } =
                        &array.shape
                    else {
                        return Err("indexed backing is not a fixed allocation");
                    };
                    let Some(count) = length.literal() else {
                        return Err("indexed backing has no possible elements");
                    };
                    if count == 0 {
                        // A concrete zero-length fixed array has no runtime elements; any checked
                        // element projection through it is unreachable (index < 0). Still verify
                        // that the owning function was selected and the element schema along any
                        // remaining projection steps matches the placed access requirement.
                        let _ = self
                            .selected
                            .function(machine)
                            .ok_or("allocation origin has no selected function")?;
                        let tip = self.zero_length_element_tip(types, *element, steps_iter)?;
                        let compatible = tip.id == required.schema
                            || matches!(
                                tip.shape,
                                terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar)
                                    if required.whole_scalar() == Some(scalar)
                                        && terminal_semantics::reference_storage_byte_width(scalar)
                                            .map(u64::from)
                                            == Some(required.source_byte_length)
                            );
                        return if compatible {
                            Ok(())
                        } else {
                            Err(
                                "actual backing does not meet the placed schema, extent or base congruence",
                            )
                        };
                    }
                    let end = count - 1;
                    path.push(StructuralPathSegment::FixedIndex(0));
                    last.push(StructuralPathSegment::FixedIndex(end));
                    if end > 0 && modulus > 1 {
                        let offset = |path: &[_]| {
                            terminal_semantics::reference_storage_region(types.iter(), root, path)
                                .map(|region| region.byte_offset)
                                .ok_or("indexed backing lacks a stride")
                        };
                        let first = offset(&path)?;
                        path.pop();
                        path.push(StructuralPathSegment::FixedIndex(1));
                        if offset(&path)? % modulus != first % modulus {
                            return Err("element stride violates placed base congruence");
                        }
                        path.pop();
                        path.push(StructuralPathSegment::FixedIndex(0));
                    }
                }
            }
        }
        let tip = terminal_semantics::runtime_structural_path_tip(types.iter(), root, &path)
            .ok_or("allocation projection has no exact schema endpoint")?;
        let region = terminal_semantics::reference_storage_region(types.iter(), root, &path)
            .ok_or("allocation projection has no complete byte region")?;
        let final_region = terminal_semantics::reference_storage_region(types.iter(), root, &last)
            .ok_or("allocation projection has no complete final byte region")?;
        let mut allocations = self
            .selected
            .function(machine)
            .ok_or("allocation origin has no selected function")?
            .local_storage_slots
            .iter()
            .filter(|slot| slot.id.structural_place() == Some(source));
        let (Some(allocation), None) = (allocations.next(), allocations.next()) else {
            return Err("backing origin has no unique actual allocation");
        };
        // Base congruence holds across arbitrary stack frame placements only when
        // the slot's alignment is a multiple of `modulus` and the field offset hits
        // the required residue modulo `modulus`.
        // Descriptor substitution retains storage coordinates, while the
        // formation has already checked the presented record schema. A recast
        // scalar must also be an exact match for the physical transfer.
        let compatible = tip.id == required.schema
            || matches!(
                tip.shape,
                terminal_psi::StructuralTypeShape::PrimitiveScalar(scalar)
                    if required.whole_scalar() == Some(scalar)
                        && !region.scalar.is_some_and(|field| field.stored_scalar != scalar || field.logical_scalar != scalar)
            );
        if compatible
            && region.byte_length == required.source_byte_length
            && u64::from(allocation.alignment) % modulus == 0
            && region.byte_offset % modulus == required.required_base.residue()
            && final_region.byte_length == region.byte_length
            && final_region.byte_offset >= region.byte_offset
            && final_region
                .byte_offset
                .checked_add(final_region.byte_length)
                .is_some_and(|end| end <= u64::from(allocation.byte_size))
        {
            Ok(())
        } else {
            Err("actual backing does not meet the placed schema, extent or base congruence")
        }
    }

    fn zero_length_element_tip<'t>(
        &self,
        types: &'t [terminal_psi::StructuralTypeDeclaration],
        element: semantic_vocabulary::StructuralTypeId,
        remaining: impl Iterator<Item = terminal_psi::ReferenceOriginProjection>,
    ) -> Result<&'t terminal_psi::StructuralTypeDeclaration, &'static str> {
        let mut current = element;
        for step in remaining {
            match step {
                terminal_psi::ReferenceOriginProjection::Exact(segment) => {
                    current = terminal_semantics::runtime_structural_path_tip(
                        types.iter(),
                        current,
                        &[segment],
                    )
                    .ok_or("allocation projection has no exact schema endpoint")?
                    .id;
                }
                terminal_psi::ReferenceOriginProjection::Element => {
                    let array =
                        terminal_semantics::runtime_structural_path_tip(types.iter(), current, &[])
                            .ok_or("indexed backing has no array declaration")?;
                    let terminal_psi::StructuralTypeShape::FixedArray { element: inner, .. } =
                        &array.shape
                    else {
                        return Err("indexed backing is not a fixed allocation");
                    };
                    current = *inner;
                }
            }
        }
        terminal_semantics::runtime_structural_path_tip(types.iter(), current, &[])
            .ok_or("allocation projection has no exact schema endpoint")
    }
}

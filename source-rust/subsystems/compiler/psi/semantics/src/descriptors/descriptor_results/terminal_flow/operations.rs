// Lowers each `TerminalMachine` operation into a `DescriptorFlowStep` with its
// result definitions, descriptor derivations, views, transports, stores, and constructors.

use super::storage_and_writes::record_owned_consumption;
use super::*;
use terminal_psi::{RecordFieldValue, element_view_establish_pair_pattern};

impl FlowAdapter<'_> {
    pub(super) fn adapt_operation(
        &mut self,
        block_id: BlockId,
        operation_index: usize,
        operation: &Operation,
        declarations: &[terminal_psi::StructuralPlaceDeclaration],
        scalar_block: bool,
    ) -> Option<()> {
        *self.failure_position = None;
        *self.failure_successor = None;
        *self.failure_detail = None;
        let position = (block_id, u32::try_from(operation_index).ok()?);
        *self.failure_position = Some(position);

        if scalar_block
            || (operation.result.structural().is_none()
                && is_pure_scalar_operation(&operation.kind))
        {
            if let Some(result) = operation.result.scalar_ref() {
                if let OperationKind::IntegerConstant {
                    value: semantic_vocabulary::IntegerValue::Unsigned(value),
                } = operation.kind
                    && let Ok(index) = u64::try_from(value)
                {
                    self.graph.unsigned_index_literals.push((result.id, index));
                }
                if self.scalar_premises {
                    self.graph
                        .payload_scalar_definitions
                        .insert(position, ScalarIdList::Single(result.id));
                }
            }
            let step = DescriptorFlowStep {
                fallthrough: Some((block_id, position.1 + 1)),
                ..Default::default()
            };
            if self.graph.flow.insert(position, step).is_some() {
                return None;
            }
            return Some(());
        }

        self.adapt_non_scalar_operation(block_id, position, operation, declarations)
    }

    pub(super) fn adapt_op_row(
        &mut self,
        block_id: BlockId,
        operation_index: usize,
        operation_row: &OpRow,
        slab: &WaveBodySlab,
        declarations: &[terminal_psi::StructuralPlaceDeclaration],
        scalar_block: bool,
    ) -> Option<()> {
        *self.failure_position = None;
        *self.failure_successor = None;
        *self.failure_detail = None;
        let position = (block_id, u32::try_from(operation_index).ok()?);
        *self.failure_position = Some(position);

        let tag = operation_row.op_tag()?;
        if operation_row.result_kind > 2 {
            return None;
        }
        if scalar_block || (operation_row.result_kind != 2 && is_pure_scalar_op_tag(tag)) {
            if operation_row.result_kind == 1 {
                let ResultFields::Scalar(result) = operation_row.header(slab).result else {
                    return None;
                };
                if tag == OpTag::IntegerConstant
                    && let OperationKind::IntegerConstant {
                        value: semantic_vocabulary::IntegerValue::Unsigned(value),
                    } = operation_row.decode_kind(slab)
                    && let Ok(index) = u64::try_from(value)
                {
                    self.graph.unsigned_index_literals.push((result.id, index));
                }
                if self.scalar_premises {
                    self.graph
                        .payload_scalar_definitions
                        .insert(position, ScalarIdList::Single(result.id));
                }
            }
            let step = DescriptorFlowStep {
                fallthrough: Some((block_id, position.1 + 1)),
                ..Default::default()
            };
            if self.graph.flow.insert(position, step).is_some() {
                return None;
            }
            return Some(());
        }

        let operation = operation_row.decode_operation(slab);
        self.adapt_non_scalar_operation(block_id, position, &operation, declarations)
    }

    fn adapt_non_scalar_operation(
        &mut self,
        block_id: BlockId,
        position: DescriptorPosition,
        operation: &Operation,
        declarations: &[terminal_psi::StructuralPlaceDeclaration],
    ) -> Option<()> {
        // An operation falls through inline to the next position with zero heap
        // allocation. Only terminators allocate `DescriptorFlowEdge` rows.
        let mut step = DescriptorFlowStep {
            fallthrough: Some((block_id, position.1 + 1)),
            ..Default::default()
        };
        self.record_scalar_observations(position, operation, &mut step)?;

        let mut needs_invocation_summary =
            matches!(
                &operation.kind,
                terminal_psi::call_structural_argument_variants!(_arguments)
            ) || matches!(&operation.kind, OperationKind::Call { .. });

        self.record_storage_uses(operation, &mut step)?;

        let result = operation.result.structural();
        if let Some(result) = result {
            self.record_operation_result(position, operation, result, declarations, &mut step)?;
        }

        self.record_payload_invalidations(position, operation, &mut step)?;
        let direct_call = self.resolve_direct_call(operation)?;

        // Every constructor establishes the same case membership,
        // whether its payload contains scalars, values or no fields.
        if let OperationKind::EstablishScalarCase { result_case, .. }
        | OperationKind::EstablishStructuralCase { result_case, .. } = &operation.kind
        {
            self.record_case_constructor(position, *result_case, result?)?;
        }
        // A locally constructed record or sum with erased lifetimes carries no
        // hidden outer borrow beyond its runtime fields (copied into child
        // slots below). Originate the outer retainer slot as `Empty`, matching
        // `EstablishZeroedStructural`.
        if matches!(
            operation.kind,
            OperationKind::EstablishRecord { .. }
                | OperationKind::EstablishScalarCase { .. }
                | OperationKind::EstablishStructuralCase { .. }
        ) && self.slot_kind == DescriptorSlotKind::BorrowedStorage
            && let Some(result) = result
            && self
                .zeroed_cases
                .types()
                .find(result.structural_type)
                .is_some_and(|declaration| {
                    declaration.has_erased_lifetimes && !declaration.shape.is_borrowed_descriptor()
                })
        {
            self.graph.originations.push(
                position,
                (
                    DescriptorLocation::whole(result.place),
                    DescriptorCallOrigin::Empty,
                ),
            );
        }

        match &operation.kind {
            OperationKind::DecomposeStructuralValue { subject } => {
                // Observe every contained descriptor through the
                // event; no value is consumed or newly derived.
                step.replace_value_inputs([self.location(subject.place, &subject.path, None)?]);
            }
            OperationKind::ReleaseReference { source, path } => {
                let source = self.location(*source, path, None)?;
                step.replace_value_inputs([source.clone()]);
                step.definitions.push(source);
                step.releases_reference = true;
            }
            OperationKind::ByteSequenceLength { source }
            | OperationKind::ElementViewLength { source } => {
                let query = super::super::contents::descriptor_contents_query_indexed(
                    self.zeroed_cases.types(),
                    source.place,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                    None,
                )?;
                step.replace_value_inputs([query.observation()]);
            }
            OperationKind::EstablishNativeCodeLayout { .. } if self.slot_kind.tracks_views() => {
                let result = result?;
                let destination =
                    native_code_layout_regions_indexed(self.zeroed_cases.types(), result)?;
                step.definitions.push(destination.clone());
                self.graph.originations.push(
                    position,
                    (
                        destination,
                        DescriptorCallOrigin::Literal {
                            machine: self.machine.id,
                            place: result.place,
                        },
                    ),
                );
            }
            OperationKind::EstablishZeroedStructural {} => {
                let result = result?;
                if self.zeroed_cases.has_zeroed_cases(result.structural_type) {
                    self.graph
                        .zeroed_case_roots
                        .insert(position, (result.place, result.structural_type));
                }
                let template = self.slot_kind.inventory_template_indexed(
                    self.zeroed_cases.types(),
                    result.structural_type,
                )?;
                if !template.slots.is_empty() {
                    self.graph.originations.extend_key(
                        position,
                        template.slots.iter().map(|path| {
                            (
                                DescriptorLocation {
                                    root: result.place,
                                    path: path.clone(),
                                },
                                DescriptorCallOrigin::Empty,
                            )
                        }),
                    );
                }
            }
            // A claim's bytes are activation storage the attempt's result
            // owns: the claim descriptor reaches that owner, as an owned
            // result reaches its own storage (resources/activation_storage.md).
            OperationKind::EstablishActivationClaim { .. } => {
                let result = result?;
                let template = self.slot_kind.inventory_template_indexed(
                    self.zeroed_cases.types(),
                    result.structural_type,
                )?;
                if !template.slots.is_empty() {
                    self.graph.originations.extend_key(
                        position,
                        template.slots.iter().map(|path| {
                            (
                                DescriptorLocation {
                                    root: result.place,
                                    path: path.clone(),
                                },
                                DescriptorCallOrigin::Argument {
                                    source: result.place,
                                    projection: Projection::new(&[]),
                                },
                            )
                        }),
                    );
                }
            }
            OperationKind::EstablishByteSequenceLiteral { destination, .. } => {
                self.graph.payload_producers.insert(position, *destination);
                let destination = DescriptorLocation::whole(*destination);
                step.definitions.push(destination.clone());
                self.graph.originations.push(
                    position,
                    (
                        destination,
                        DescriptorCallOrigin::Literal {
                            machine: self.machine.id,
                            place: *destination_root(&operation.kind)?,
                        },
                    ),
                );
            }
            OperationKind::BorrowAt { address, .. } => {
                let origin = self.address_origin(*address);
                self.graph.native_address_borrow_indexed(
                    self.zeroed_cases.types(),
                    position,
                    &mut step,
                    operation.id,
                    result?,
                    origin.observed_sources(),
                    origin.exact,
                    origin.parameters.clone(),
                    origin.opaque,
                )?;
            }
            OperationKind::UpgradeMutability { source } => {
                self.graph.mutability_upgrade_indexed(
                    self.zeroed_cases.types(),
                    position,
                    &mut step,
                    source,
                    result?,
                )?;
            }
            OperationKind::EstablishAccessReference { resident, .. }
                if self.slot_kind == DescriptorSlotKind::AccessOrigins
                    || self.slot_kind.tracks_references() =>
            {
                let result = result?;
                let StructuralTypeShape::Reference {
                    referent: carrier, ..
                } = self
                    .zeroed_cases
                    .types()
                    .find(result.structural_type)?
                    .shape
                else {
                    return None;
                };
                let projection = if resident.is_some() {
                    Projection::new(&[]).into_resident_extent_view()
                } else {
                    Projection::new(&[])
                };
                self.graph.originations.push(
                    position,
                    (
                        DescriptorLocation::whole(result.place),
                        DescriptorCallOrigin::AccessFormation {
                            machine: self.machine.id,
                            operation: operation.id,
                            place: result.place,
                            carrier,
                            projection,
                        },
                    ),
                );
            }
            element_view_establish_pair_pattern!(source, ..)
            | OperationKind::EstablishAccessReference { source, .. }
            | OperationKind::EstablishReference { source, .. } => {
                self.adapt_reference_capture(position, operation, source, result?, &mut step)?;
            }
            OperationKind::ByteSequenceSubslice {
                source, start, end, ..
            }
            | OperationKind::ElementViewSubslice {
                source, start, end, ..
            } => {
                let query = super::super::contents::descriptor_contents_query_indexed(
                    self.zeroed_cases.types(),
                    source.place,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                    None,
                )?;
                let source = query.observation();
                step.replace_value_inputs([source.clone()]);
                let destination = DescriptorLocation::whole(result?.place);
                step.derivations.push((source.clone(), destination.clone()));
                self.graph
                    .contents_queries
                    .insert((position, source.clone(), destination.clone()), query);
                self.graph.projections.insert(
                    (position, source, destination),
                    Projection::window(*start, *end, position),
                );
            }
            // The fixed-array reference presents the source view's whole
            // window, so its payload is the view's own.
            OperationKind::ElementViewFixedArray { source, .. } => {
                let query = super::super::contents::descriptor_contents_query_indexed(
                    self.zeroed_cases.types(),
                    source.place,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                    None,
                )?;
                let source = query.observation();
                step.replace_value_inputs([source.clone()]);
                let result = result?;
                let StructuralTypeShape::Reference { referent, .. } = self
                    .zeroed_cases
                    .types()
                    .find(result.structural_type)?
                    .shape
                else {
                    return None;
                };
                let destination = DescriptorLocation::whole(result.place);
                step.derivations.push((source.clone(), destination.clone()));
                self.graph
                    .contents_queries
                    .insert((position, source.clone(), destination.clone()), query);
                self.graph.projections.insert(
                    (position, source, destination),
                    Projection::fixed_array_presentation(referent),
                );
            }
            terminal_psi::structural_leaf_copy_pair_pattern!()
            | OperationKind::MoveStructuralValue { .. }
            | OperationKind::ReclassifyStorage { .. }
            | OperationKind::TransformContent { .. } => {
                self.adapt_structural_transport(position, operation, result?, &mut step)?;
            }
            OperationKind::StructuralByteSequenceFieldLength {
                source,
                path,
                field,
            }
            | OperationKind::StructuralByteSequenceFieldRead {
                source,
                path,
                field,
                ..
            } => {
                if let Some(source) = self.location(*source, path, Some(*field)) {
                    step.replace_value_inputs([source]);
                } else {
                    step.may_escape = true;
                }
            }
            OperationKind::MoveStructuralField {
                source,
                path,
                field,
                ..
            } => {
                let result = result?;
                let scalar_expressions = &self.scalar_expressions;
                let machine = self.machine;
                let scalar_formals = &self.scalar_formals;
                let selector = |value| {
                    let expressions = scalar_expressions.get_or_init(|| {
                        super::super::payload_predicates::TerminalScalarExpressions::new(machine)
                    });
                    super::super::entry_selector(expressions.expression(value)?, |id| {
                        scalar_formals.binary_search(&id).is_ok()
                    })
                };
                let transfers = super::super::contents::descriptor_contents_transfers_indexed(
                    self.zeroed_cases.types(),
                    self.slot_kind,
                    DescriptorContentsOperand {
                        root: *source,
                        root_type: *self.graph.place_types.get(source)?,
                        path,
                        field: *field,
                    },
                    DescriptorContentsOperand {
                        root: result.place,
                        root_type: result.structural_type,
                        path: &[],
                        field: None,
                    },
                    result.structural_type,
                    true,
                    selector,
                )?;
                if !transfers.is_empty() {
                    self.graph.contents_transfers.insert(position, transfers);
                }
                if let Some(source) = self.location(*source, path, *field) {
                    let destination = DescriptorLocation::whole(result.place);
                    step.replace_value_inputs([source.clone()]);
                    step.definitions.push(source.clone());
                    step.copy_value(source, destination);
                } else {
                    step.may_escape = true;
                }
            }
            OperationKind::StoreStructuralField {
                destination,
                path,
                field,
                value,
                ..
            } => {
                self.adapt_store_structural_field(
                    position,
                    *destination,
                    path,
                    *field,
                    value,
                    &mut step,
                )?;
            }
            OperationKind::StructuralByteViewFieldStore {
                destination,
                path,
                field,
                source,
                ..
            } => {
                let root_type = *self.graph.place_types.get(destination)?;
                let scalar_expressions = &self.scalar_expressions;
                let machine = self.machine;
                let scalar_formals = &self.scalar_formals;
                let selector = |value| {
                    let expressions = scalar_expressions.get_or_init(|| {
                        super::super::payload_predicates::TerminalScalarExpressions::new(machine)
                    });
                    super::super::entry_selector(expressions.expression(value)?, |id| {
                        scalar_formals.binary_search(&id).is_ok()
                    })
                };
                super::super::descriptor_leaf_store_indexed(
                    super::super::DescriptorStoreFlow {
                        position,
                        transfers: &mut self.graph.contents_transfers,
                        unresolved: &mut self.graph.unresolved_contents_writes,
                    },
                    &mut step,
                    self.zeroed_cases.types(),
                    self.slot_kind,
                    super::super::DescriptorContentsOperand {
                        root: *destination,
                        root_type,
                        path,
                        field: *field,
                    },
                    *source,
                    selector,
                )?;
            }
            OperationKind::EstablishPrimitiveLocal { value, .. } => {
                let destination = self.location(result?.place, &[], None)?;
                step.scalar_value_stores.push((destination.clone(), *value));
                if self.scalar_premises
                    && let Some(value) = self.scalar_expression(*value)
                {
                    self.graph
                        .scalar_payload_writes
                        .push(position, (destination, value));
                }
            }
            OperationKind::EstablishScalarArray { elements } => {
                let result = result?;
                if crate::scalar_array_application_leaf(
                    self.zeroed_cases.types(),
                    result.structural_type,
                )
                .is_none()
                {
                    for (ordinal, value) in elements.iter().enumerate() {
                        let path = crate::scalars::scalar_array::scalar_array_leaf_path_indexed(
                            self.zeroed_cases.types(),
                            result.structural_type,
                            u64::try_from(ordinal).ok()?,
                        )?;
                        let destination = self.location(result.place, &path, None)?;
                        step.scalar_value_stores.push((destination.clone(), *value));
                        if self.scalar_premises
                            && let Some(value) = self.scalar_expression(*value)
                        {
                            self.graph
                                .scalar_payload_writes
                                .push(position, (destination, value));
                        }
                    }
                }
            }
            OperationKind::EstablishStructuralArray { elements } => {
                self.adapt_structural_array(position, elements, result?, &mut step)?;
            }
            OperationKind::ElementViewRead {
                source,
                index,
                obligation,
                path,
                ..
            } => {
                if let Some(result) = result {
                    let mut selected = Vec::with_capacity(source.path.len() + 1 + path.len());
                    selected.extend_from_slice(&source.path);
                    selected.push(StructuralPathSegment::RuntimeIndex {
                        index: *index,
                        obligation: *obligation,
                    });
                    selected.extend_from_slice(path);
                    let scalar_expressions = &self.scalar_expressions;
                    let machine = self.machine;
                    let scalar_formals = &self.scalar_formals;
                    let selector = |value| {
                        let expressions = scalar_expressions.get_or_init(|| {
                            super::super::payload_predicates::TerminalScalarExpressions::new(
                                machine,
                            )
                        });
                        super::super::entry_selector(expressions.expression(value)?, |id| {
                            scalar_formals.binary_search(&id).is_ok()
                        })
                    };
                    let transfers = super::super::contents::descriptor_contents_transfers_indexed(
                        self.zeroed_cases.types(),
                        self.slot_kind,
                        DescriptorContentsOperand {
                            root: source.place,
                            root_type: *self.graph.place_types.get(&source.place)?,
                            path: &selected,
                            field: None,
                        },
                        DescriptorContentsOperand {
                            root: result.place,
                            root_type: result.structural_type,
                            path: &[],
                            field: None,
                        },
                        result.structural_type,
                        false,
                        selector,
                    )?;
                    if !transfers.is_empty() {
                        self.graph.contents_transfers.insert(position, transfers);
                    }
                } else if operation.result.scalar_ref().is_none() {
                    return None;
                }
            }
            OperationKind::EstablishRecord { fields }
            | OperationKind::EstablishStructuralCase { fields, .. } => {
                self.adapt_record_or_case(position, operation, fields, result, &mut step)?;
            }
            OperationKind::CallMachine {
                contract,
                structural_arguments,
                ..
            } => {
                self.adapt_call_machine(
                    position,
                    operation,
                    *contract,
                    structural_arguments,
                    result,
                    &mut step,
                )?;
            }
            _ if direct_call.is_some() => {
                let (callee, structural_arguments) = direct_call?;
                self.adapt_direct_call(
                    position,
                    operation,
                    callee,
                    structural_arguments,
                    result,
                    &mut step,
                )?;
            }
            OperationKind::BoundaryCall {
                boundary,
                structural_arguments,
                ..
            } => {
                self.adapt_boundary_call(
                    position,
                    operation,
                    *boundary,
                    structural_arguments,
                    result,
                    &mut step,
                    &mut needs_invocation_summary,
                )?;
            }
            OperationKind::CpuSupports { .. }
            | OperationKind::ActivateTaskRegister { .. }
            | OperationKind::PackedIntegerUnary { .. }
            | OperationKind::PackedIntegerBinary { .. }
            | OperationKind::PackedIntegerTernary { .. }
            | OperationKind::PackedFloatUnary { .. }
            | OperationKind::PackedFloatBinary { .. }
            | OperationKind::PackedFloatTernary { .. }
            | OperationKind::ReadTaskRegister { .. }
            | OperationKind::ReloadSegmentDescriptors { .. }
            | OperationKind::ReadSegmentSelector { .. }
            | OperationKind::ReadScalarApplication { .. }
            | OperationKind::EstablishNativeCodeLayout { .. }
            | OperationKind::MachineAddress { .. }
            | OperationKind::StorageAddress { .. }
            | OperationKind::StorageAlignment { .. }
            | OperationKind::FixedArrayLength { .. }
            | OperationKind::GlobalDescriptorTable { .. }
            | OperationKind::FxState { .. }
            | OperationKind::ReleaseActivationClaim { .. }
            | OperationKind::SplitActivationClaim { .. }
            | OperationKind::MergeActivationClaim { .. }
            | OperationKind::EstablishStructuralLocal { .. }
            | OperationKind::PrimitiveScalarRead { .. }
            | OperationKind::StructuralByteSequenceFieldByteStore { .. }
            | OperationKind::WriteOnlyPrimitiveStore { .. }
            | OperationKind::ByteSequenceStore { .. }
            | OperationKind::StructuralByteSequenceFieldStore { .. }
            | OperationKind::StructuralScalarFieldStore { .. }
            | OperationKind::EstablishScalarCase { .. }
            | OperationKind::StructuralCaseMembership { .. }
            | OperationKind::EstablishByteSequenceConcatenation { .. }
            | OperationKind::ByteSequenceRead { .. }
            | OperationKind::ByteSequenceWrite { .. }
            | OperationKind::ByteSequencePredicate { .. }
            | OperationKind::ByteSequenceEqual { .. }
            | OperationKind::ElementViewWrite { .. }
            | OperationKind::EstablishTrivialAffineLocal { .. }
            | OperationKind::SelectMachine { .. }
            | OperationKind::Call { .. }
            | OperationKind::CallUnit { .. }
            | OperationKind::CallStructuralScalar { .. }
            | OperationKind::CallStructural { .. }
            | OperationKind::CallStructuralWithScalarArguments { .. }
            | OperationKind::PortWrite { .. }
            | OperationKind::RegisterAccess { .. }
            | OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::FloatResultPolicy { .. }
            | OperationKind::IeeeFloatCompare { .. }
            | OperationKind::ScalarRepresentationView { .. }
            | OperationKind::NearestIeeeFloatFusedMultiplyAdd { .. }
            | OperationKind::ScalarStructuralField { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerBitOp { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::TrappingInteger { .. }
            | OperationKind::AtomicAccess { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. } => {}
        }

        // Record unresolved invocations only after attempting exact
        // construction; a later cohort cannot overwrite unknown effects.
        if needs_invocation_summary && !self.graph.calls.contains_key(&position) {
            self.graph.calls.insert(position, None);
        }
        record_owned_consumption(
            self.module,
            self.zeroed_cases.types(),
            &self.graph.place_types,
            &self.owned_place_retained,
            operation,
            &mut step,
        )?;
        // Borrowing a carrier slot makes a child resource, not
        // another spelling of the parent's permission. Payload
        // and residence still follow the captured address.
        if !matches!(
            operation.kind,
            OperationKind::EstablishReference { .. }
                | OperationKind::BorrowAt { .. }
                | OperationKind::UpgradeMutability { .. }
                | OperationKind::EstablishAccessReference { .. }
                | OperationKind::EstablishElementView { .. }
                | OperationKind::EstablishMutableElementView { .. }
        ) {
            step.authority_derivations = step.derivations.clone();
        }
        step.fallthrough = Some((block_id, position.1 + 1));
        if self.graph.flow.insert(position, step).is_some() {
            return None;
        }
        Some(())
    }

    fn record_operation_result(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        result: &terminal_psi::StructuralOperationResult,
        declarations: &[terminal_psi::StructuralPlaceDeclaration],
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        self.graph.payload_producers.insert(position, result.place);
        let index = declarations
            .binary_search_by_key(&result.place, |row| row.id)
            .ok()?;
        if declarations[index].kind
            != (StructuralPlaceKind::OperationResult {
                producer: operation.id,
                structural_type: result.structural_type,
            })
        {
            return None;
        }
        if self.graph.places[index]
            .producer
            .replace(position)
            .is_some()
        {
            return None;
        }
        step.definitions
            .push(DescriptorLocation::whole(result.place));
        let types = self.zeroed_cases.types();
        if !types.is_descriptor(result.structural_type)
            && !self
                .slot_kind
                .is_slot_indexed(types, result.structural_type)
        {
            self.graph.originations.push(
                position,
                (
                    DescriptorLocation::whole(result.place),
                    DescriptorCallOrigin::Argument {
                        source: result.place,
                        projection: Projection::new(&[]),
                    },
                ),
            );
        }
        Some(())
    }

    fn record_case_constructor(
        &mut self,
        position: DescriptorPosition,
        result_case: semantic_vocabulary::StructuralCaseId,
        result: &terminal_psi::StructuralOperationResult,
    ) -> Option<()> {
        self.graph.case_constructors.insert(
            position,
            [DescriptorCasePredicate {
                subject: DescriptorLocation::whole(result.place).into(),
                case: result_case,
            }],
        );
        let types = self.zeroed_cases.types();
        let shape = &types.find(result.structural_type)?.shape;
        let cases = match shape {
            terminal_psi::sum_or_mixed_shape_pattern!(cases) => cases,
            _ => return None,
        };
        terminal_psi::find_structural_case(cases, result_case)?;
        for path in &self
            .slot_kind
            .inventory_template_indexed(types, result.structural_type)?
            .slots
        {
            if matches!(
                path.first(),
                Some(crate::descriptors::descriptor_lifetimes::DescriptorPathSegment::Case(case))
                    if *case != result_case
            ) {
                self.graph.originations.push(
                    position,
                    (
                        DescriptorLocation {
                            root: result.place,
                            path: path.clone(),
                        },
                        DescriptorCallOrigin::Empty,
                    ),
                );
            }
        }
        Some(())
    }

    fn adapt_reference_capture(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        source: &StructuralArgument,
        result: &terminal_psi::StructuralOperationResult,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let types = self.zeroed_cases.types();
        let destination = DescriptorLocation::whole(result.place);
        let source_root_type = *self.graph.place_types.get(&source.place)?;
        let (source_location, mut backing_projection, capture) = captured_storage_source_indexed(
            types,
            source.place,
            &source.path,
            source_root_type,
            position,
        )?;
        if let OperationKind::EstablishReference {
            storage: Some(storage),
            ..
        } = &operation.kind
        {
            let StructuralTypeShape::Reference { referent, .. } =
                types.find(result.structural_type)?.shape
            else {
                return None;
            };
            // The loan keeps the source address and its
            // new presentation together. Dropping this
            // step would compare the record to its bytes
            // as though they were different allocations.
            if let Some((end, _)) = storage.window_end {
                let prefix = backing_projection.unwrap_or_else(|| Projection::new(&[]));
                backing_projection = Some(prefix.with_presented_window(
                    storage.byte_offset,
                    end,
                    position,
                    Some(referent),
                ));
            }
            let view = Projection::new(&[StructuralPathSegment::RepresentationView {
                structural_type: referent,
                stored_scalar: storage.projection_scalar(&types.find(referent)?.shape),
            }]);
            backing_projection = Some(match backing_projection {
                Some(prefix) => prefix.then(&view),
                None => view,
            });
        }
        if matches!(
            operation.kind,
            OperationKind::EstablishAccessReference {
                resident: Some(_),
                ..
            }
        ) {
            backing_projection = Some(
                backing_projection
                    .unwrap_or_else(|| Projection::new(&[]))
                    .into_resident_extent_view(),
            );
        }
        step.derivations
            .push((source_location.clone(), destination.clone()));
        // Inline collections lend their current storage
        // address, just as references do. A view of another
        // descriptor instead retains that descriptor's
        // payload origin, never the descriptor's home.
        let (captures_storage, preserves_coordinates) = match &operation.kind {
            element_view_establish_pair_pattern!(source, element, region, ..) => {
                let access = if matches!(operation.kind, OperationKind::EstablishElementView { .. })
                {
                    StructuralAccess::SharedBorrow
                } else {
                    StructuralAccess::MutableBorrow
                };
                let is_borrowed_view =
                    crate::descriptor_results::is_borrowed_view_source(self.machine, types, source);
                let collection_tip =
                    crate::runtime_structural_path_tip(types, source_root_type, &source.path);
                let captures_storage = collection_tip
                    .and_then(|collection| {
                        crate::storage::collection_backing::collection_backing_indexed(
                            types,
                            collection.id,
                            *element,
                        )
                    })
                    .is_some_and(|backing| match backing.storage {
                        crate::CollectionStorage::Inline => true,
                        crate::CollectionStorage::Borrowed if !is_borrowed_view => true,
                        crate::CollectionStorage::Borrowed => {
                            step.view_reborrow = Some(access);
                            false
                        }
                    });
                let preserves_coordinates = collection_tip.is_some_and(|collection| {
                    crate::storage::collection_backing::collection_view_preserves_coordinates_indexed(
                        types,
                        collection.id,
                        *element,
                        *region,
                    )
                });
                (captures_storage, preserves_coordinates)
            }
            _ => (true, true),
        };
        if capture == CapturedBacking::StorageAddress && captures_storage {
            self.graph.storage_derivations.insert((
                position,
                source_location.clone(),
                destination.clone(),
            ));
        }
        if !preserves_coordinates {
            let projection = backing_projection.get_or_insert_with(|| Projection::new(&[]));
            if let OperationKind::EstablishElementView {
                element,
                region: terminal_psi::ElementViewRegion::WholeRepresentation { .. },
                ..
            } = &operation.kind
                && source.access == StructuralAccess::SharedBorrow
                && let Some(StructuralTypeShape::ElementView {
                    element: original, ..
                }) = crate::runtime_structural_path_tip(types, source_root_type, &source.path)
                    .map(|declaration| &declaration.shape)
            {
                projection.convert_view(*original, *element);
            } else {
                projection.forget_address();
            }
        }
        if let Some(projection) = backing_projection {
            self.graph
                .projections
                .insert((position, source_location, destination.clone()), projection);
        }
        self.graph
            .originations
            .retain_key(&position, |(location, _)| location != &destination);
        Some(())
    }

    fn adapt_structural_transport(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        result: &terminal_psi::StructuralOperationResult,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let types = self.zeroed_cases.types();
        let destination = DescriptorLocation::whole(result.place);
        let source = match &operation.kind {
            OperationKind::StructuralLeafCopy { source, path } => {
                self.location(*source, path, None)
            }
            OperationKind::MoveStructuralValue { source }
            | OperationKind::ReclassifyStorage { source }
            | OperationKind::TransformContent { source, .. } => {
                self.location(source.place, &source.path, None)
            }
            OperationKind::StructuralCaseLeafCopy { source, path } => types
                .canonical_descriptor_location(*source, *self.graph.place_types.get(source)?, path),
            _ => unreachable!("selected structural value transport"),
        };
        if let Some(source) = source {
            step.replace_value_inputs([source.clone()]);
            if matches!(operation.kind, OperationKind::TransformContent { .. }) {
                step.derivations.push((source, destination.clone()));
            } else {
                step.copy_value(source, destination.clone());
            }
        } else if let OperationKind::StructuralLeafCopy { source, path } = &operation.kind {
            let scalar_expressions = &self.scalar_expressions;
            let machine = self.machine;
            let scalar_formals = &self.scalar_formals;
            let selector = |value| {
                let expressions = scalar_expressions.get_or_init(|| {
                    super::super::payload_predicates::TerminalScalarExpressions::new(machine)
                });
                super::super::entry_selector(expressions.expression(value)?, |id| {
                    scalar_formals.binary_search(&id).is_ok()
                })
            };
            let query = super::super::contents::descriptor_contents_query_with_indexed(
                types,
                *source,
                *self.graph.place_types.get(source)?,
                path,
                None,
                selector,
            );
            step.record_selected_copy_indexed(
                types,
                self.slot_kind,
                position,
                &mut self.graph.contents_queries,
                (query, *self.graph.place_types.get(source)?),
                (result.place, result.structural_type),
            );
        } else if matches!(
            &operation.kind,
            OperationKind::MoveStructuralValue { source }
                if self.graph.place_types.get(&source.place).is_some_and(|root_type| {
                    super::super::invocation::erased_argument_runtime_prefix(
                        types,
                        *root_type,
                        &source.path,
                    )
                    .is_some()
                })
        ) {
            // Moving a zero-byte `[erased]` field carries no runtime descriptors.
        } else {
            step.may_escape = true;
        }
        if types.is_descriptor(result.structural_type)
            || types.any_with_id(result.structural_type, |ty| {
                matches!(ty.shape, StructuralTypeShape::Reference { .. })
            })
        {
            self.graph
                .originations
                .retain_key(&position, |(location, _)| location != &destination);
        }
        Some(())
    }

    fn adapt_store_structural_field(
        &mut self,
        position: DescriptorPosition,
        destination: PlaceId,
        path: &[StructuralPathSegment],
        field: Option<StructuralFieldId>,
        value: &StructuralArgument,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let types = self.zeroed_cases.types();
        let value_root_type = *self.graph.place_types.get(&value.place)?;
        let destination_root_type = *self.graph.place_types.get(&destination)?;
        let value_type =
            crate::runtime_structural_path_tip(types, value_root_type, &value.path)?.id;
        let scalar_expressions = &self.scalar_expressions;
        let machine = self.machine;
        let scalar_formals = &self.scalar_formals;
        let selector = |value| {
            let expressions = scalar_expressions.get_or_init(|| {
                super::super::payload_predicates::TerminalScalarExpressions::new(machine)
            });
            super::super::entry_selector(expressions.expression(value)?, |id| {
                scalar_formals.binary_search(&id).is_ok()
            })
        };
        let transfers = super::super::contents::descriptor_contents_transfers_indexed(
            types,
            self.slot_kind,
            DescriptorContentsOperand {
                root: value.place,
                root_type: value_root_type,
                path: &value.path,
                field: None,
            },
            DescriptorContentsOperand {
                root: destination,
                root_type: destination_root_type,
                path,
                field,
            },
            value_type,
            false,
            selector,
        )?;
        if let (Some(destination), Some(source)) = (
            self.location(destination, path, field),
            self.location(value.place, &value.path, None),
        ) {
            step.definitions.push(destination.clone());
            step.copy_value(source, destination.clone());
            if destination.path.is_empty()
                && !types.is_descriptor(destination_root_type)
                && !self.slot_kind.is_slot_indexed(types, destination_root_type)
            {
                self.graph.originations.push(
                    position,
                    (
                        destination.clone(),
                        DescriptorCallOrigin::Argument {
                            source: destination.root,
                            projection: Projection::new(&[]),
                        },
                    ),
                );
            }
        } else {
            step.definitions
                .extend(self.slot_kind.overwritten_slots_indexed(
                    types,
                    destination,
                    destination_root_type,
                    path,
                    field,
                    &transfers,
                )?);
            // A runtime index hides the exact destination slot. Storing an
            // owned value without descriptors cannot export the view used to
            // address that slot. Keep its write and any prior escape evidence.
            step.may_escape |= value.access != StructuralAccess::Owned
                || !plain_owned_shape_indexed(types, value_type);
        }
        if !transfers.is_empty() {
            self.graph.contents_transfers.insert(position, transfers);
        }
        Some(())
    }

    fn adapt_structural_array(
        &mut self,
        position: DescriptorPosition,
        elements: &[StructuralArgument],
        result: &terminal_psi::StructuralOperationResult,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let types = self.zeroed_cases.types();
        let (element, stored) = match types.find(result.structural_type)?.shape {
            StructuralTypeShape::ElementView {
                element,
                access: None | Some(StructuralAccess::SharedBorrow),
            } => (element, true),
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Literal(length),
            } if usize::try_from(length).ok() == Some(elements.len()) => (element, false),
            StructuralTypeShape::FixedArray {
                element,
                length: terminal_psi::ArrayExtent::Application(_),
            } => (element, true),
            _ => return None,
        };
        if stored {
            // These ordinals belong to this constructor's
            // real operand roster. They are not unchecked
            // source indexes under a view descriptor.
            self.graph.originations.push(
                position,
                (
                    DescriptorLocation::whole(result.place),
                    DescriptorCallOrigin::Argument {
                        source: result.place,
                        projection: Projection::new(&[]),
                    },
                ),
            );
        }
        for (index, source) in elements.iter().enumerate() {
            if source.access != StructuralAccess::Owned
                || source.place == result.place
                || crate::runtime_structural_path_tip(
                    types,
                    *self.graph.place_types.get(&source.place)?,
                    &source.path,
                )?
                .id != element
            {
                return None;
            }
            let index = u64::try_from(index).ok()?;
            let destination = if stored {
                DescriptorLocation {
                    root: result.place,
                    path: vec![DescriptorPathSegment::FixedIndex(index)],
                }
            } else {
                self.location(
                    result.place,
                    &[StructuralPathSegment::FixedIndex(index)],
                    None,
                )?
            };
            let source = self.location(source.place, &source.path, None)?;
            step.copy_value(source, destination);
        }
        Some(())
    }

    fn adapt_record_or_case(
        &mut self,
        position: DescriptorPosition,
        operation: &Operation,
        fields: &[terminal_psi::RecordFieldInitializer],
        result: Option<&terminal_psi::StructuralOperationResult>,
        step: &mut DescriptorFlowStep,
    ) -> Option<()> {
        let is_package = !self.module.execution.packages.schemas.is_empty()
            && result.is_some_and(|result| {
                crate::packages::schema(self.module, result.structural_type).is_ok()
            });
        for (field_ordinal, field) in fields.iter().enumerate() {
            let destination = match &operation.kind {
                OperationKind::EstablishStructuralCase { result_case, .. } => {
                    let shape = &self
                        .zeroed_cases
                        .types()
                        .find(result?.structural_type)?
                        .shape;
                    let path = terminal_psi::structural_case_initializer_path(
                        shape,
                        *result_case,
                        field_ordinal,
                        field.field,
                    )?;
                    self.location(result?.place, &path, None)?
                }
                _ => self.location(result?.place, &[], Some(field.field))?,
            };
            if let RecordFieldValue::Scalar { value, .. }
            | RecordFieldValue::PendingScalar { value } = &field.value
            {
                step.scalar_value_stores.push((destination.clone(), *value));
                if self.scalar_premises
                    && let Some(value) = self.scalar_expression(*value)
                {
                    self.graph
                        .scalar_payload_writes
                        .push(position, (destination.clone(), value));
                }
            }
            if let Some(source) = field.value.as_structural() {
                if let Some(source) = self.location(source.place, &source.path, None) {
                    if is_package {
                        let source_type = *self.graph.place_types.get(&source.root)?;
                        step.copy_package_field(
                            self.zeroed_cases.types(),
                            (source, source_type),
                            (destination, result?.structural_type),
                        )?;
                    } else {
                        step.copy_value(source, destination);
                    }
                } else {
                    step.may_escape = true;
                }
            }
        }
        Some(())
    }
}

// Must remain a strict subset of operations for which
// `record_payload_invalidations`, `record_scalar_observations`,
// `record_storage_uses`, and `record_owned_consumption` are all no-ops.
pub(super) fn is_pure_scalar_operation(kind: &OperationKind) -> bool {
    matches!(
        kind,
        OperationKind::IntegerConstant { .. }
            | OperationKind::BooleanConstant { .. }
            | OperationKind::IeeeFloatConstant { .. }
            | OperationKind::BooleanNot { .. }
            | OperationKind::BooleanEqual { .. }
            | OperationKind::IntegerEqual { .. }
            | OperationKind::IntegerLessThan { .. }
            | OperationKind::IntegerLessOrEqual { .. }
            | OperationKind::IntegerBitwiseNot { .. }
            | OperationKind::IntegerWiden { .. }
            | OperationKind::IntegerExactCast { .. }
            | OperationKind::IntegerBitwiseAnd { .. }
            | OperationKind::IntegerBitwiseOr { .. }
            | OperationKind::IntegerBitwiseXor { .. }
            | OperationKind::WrappingIntegerShiftLeft { .. }
            | OperationKind::WrappingIntegerShiftRight { .. }
            | OperationKind::ExactIntegerShiftLeft { .. }
            | OperationKind::ExactIntegerShiftRight { .. }
            | OperationKind::ExactIntegerAdd { .. }
            | OperationKind::ExactIntegerSubtract { .. }
            | OperationKind::ExactIntegerMultiply { .. }
            | OperationKind::ExactIntegerDivide { .. }
            | OperationKind::ExactIntegerRemainder { .. }
            | OperationKind::WrappingIntegerDivide { .. }
            | OperationKind::WrappingIntegerRemainder { .. }
            | OperationKind::SaturatingIntegerDivide { .. }
            | OperationKind::SaturatingIntegerRemainder { .. }
            | OperationKind::WrappingIntegerAdd { .. }
            | OperationKind::SaturatingIntegerAdd { .. }
            | OperationKind::WrappingIntegerSubtract { .. }
            | OperationKind::SaturatingIntegerSubtract { .. }
            | OperationKind::WrappingIntegerMultiply { .. }
            | OperationKind::SaturatingIntegerMultiply { .. }
            | OperationKind::AtomicFence { .. }
            | OperationKind::ScalarSelect { .. }
            | OperationKind::ScalarClassify { .. }
            | OperationKind::ScalarDeclassify { .. }
    )
}

/// Exhaustive tag-level mirror of [`is_pure_scalar_operation`] so the slab path
/// skips decoding `OperationKind` on pure-scalar operations without wildcards.
pub(super) fn is_pure_scalar_op_tag(tag: OpTag) -> bool {
    match tag {
        OpTag::IntegerConstant
        | OpTag::BooleanConstant
        | OpTag::IeeeFloatConstant
        | OpTag::BooleanNot
        | OpTag::BooleanEqual
        | OpTag::IntegerEqual
        | OpTag::IntegerLessThan
        | OpTag::IntegerLessOrEqual
        | OpTag::IntegerBitwiseNot
        | OpTag::IntegerWiden
        | OpTag::IntegerExactCast
        | OpTag::IntegerBitwiseAnd
        | OpTag::IntegerBitwiseOr
        | OpTag::IntegerBitwiseXor
        | OpTag::WrappingIntegerShiftLeft
        | OpTag::WrappingIntegerShiftRight
        | OpTag::ExactIntegerShiftLeft
        | OpTag::ExactIntegerShiftRight
        | OpTag::ExactIntegerAdd
        | OpTag::ExactIntegerSubtract
        | OpTag::ExactIntegerMultiply
        | OpTag::ExactIntegerDivide
        | OpTag::ExactIntegerRemainder
        | OpTag::WrappingIntegerDivide
        | OpTag::WrappingIntegerRemainder
        | OpTag::SaturatingIntegerDivide
        | OpTag::SaturatingIntegerRemainder
        | OpTag::WrappingIntegerAdd
        | OpTag::SaturatingIntegerAdd
        | OpTag::WrappingIntegerSubtract
        | OpTag::SaturatingIntegerSubtract
        | OpTag::WrappingIntegerMultiply
        | OpTag::SaturatingIntegerMultiply
        | OpTag::AtomicFence
        | OpTag::ScalarSelect
        | OpTag::ScalarClassify
        | OpTag::ScalarDeclassify => true,
        OpTag::CpuSupports
        | OpTag::ActivateTaskRegister
        | OpTag::PackedIntegerUnary
        | OpTag::PackedIntegerBinary
        | OpTag::PackedIntegerTernary
        | OpTag::PackedFloatUnary
        | OpTag::PackedFloatBinary
        | OpTag::PackedFloatTernary
        | OpTag::ReadTaskRegister
        | OpTag::ReloadSegmentDescriptors
        | OpTag::ReadSegmentSelector
        | OpTag::ReadScalarApplication
        | OpTag::EstablishNativeCodeLayout
        | OpTag::MachineAddress
        | OpTag::BorrowAt
        | OpTag::UpgradeMutability
        | OpTag::StorageAddress
        | OpTag::StorageAlignment
        | OpTag::FixedArrayLength
        | OpTag::GlobalDescriptorTable
        | OpTag::FxState
        | OpTag::EstablishAccessReference
        | OpTag::EstablishReference
        | OpTag::ReleaseReference
        | OpTag::EstablishScalarArray
        | OpTag::EstablishActivationClaim
        | OpTag::ReleaseActivationClaim
        | OpTag::SplitActivationClaim
        | OpTag::MergeActivationClaim
        | OpTag::EstablishStructuralArray
        | OpTag::EstablishZeroedStructural
        | OpTag::EstablishStructuralLocal
        | OpTag::EstablishPrimitiveLocal
        | OpTag::PrimitiveScalarRead
        | OpTag::StructuralByteSequenceFieldLength
        | OpTag::StructuralByteSequenceFieldByteStore
        | OpTag::WriteOnlyPrimitiveStore
        | OpTag::ByteSequenceStore
        | OpTag::StructuralByteSequenceFieldStore
        | OpTag::StructuralByteViewFieldStore
        | OpTag::StructuralByteSequenceFieldRead
        | OpTag::StructuralScalarFieldStore
        | OpTag::MoveStructuralField
        | OpTag::StoreStructuralField
        | OpTag::EstablishScalarCase
        | OpTag::EstablishStructuralCase
        | OpTag::StructuralCaseMembership
        | OpTag::MoveStructuralValue
        | OpTag::ReclassifyStorage
        | OpTag::DecomposeStructuralValue
        | OpTag::TransformContent
        | OpTag::StructuralLeafCopy
        | OpTag::StructuralCaseLeafCopy
        | OpTag::EstablishByteSequenceConcatenation
        | OpTag::EstablishByteSequenceLiteral
        | OpTag::ByteSequenceLength
        | OpTag::ByteSequenceRead
        | OpTag::ByteSequenceWrite
        | OpTag::ByteSequenceSubslice
        | OpTag::ByteSequencePredicate
        | OpTag::ByteSequenceEqual
        | OpTag::EstablishElementView
        | OpTag::EstablishMutableElementView
        | OpTag::ElementViewLength
        | OpTag::ElementViewRead
        | OpTag::ElementViewSubslice
        | OpTag::ElementViewFixedArray
        | OpTag::ElementViewWrite
        | OpTag::EstablishTrivialAffineLocal
        | OpTag::EstablishRecord
        | OpTag::SelectMachine
        | OpTag::CallMachine
        | OpTag::Call
        | OpTag::CallUnit
        | OpTag::CallStructuralScalar
        | OpTag::CallStructural
        | OpTag::CallStructuralWithScalarArguments
        | OpTag::BoundaryCall
        | OpTag::PortWrite
        | OpTag::RegisterAccess
        | OpTag::FloatResultPolicy
        | OpTag::IeeeFloatCompare
        | OpTag::ScalarRepresentationView
        | OpTag::NearestIeeeFloatFusedMultiplyAdd
        | OpTag::ScalarStructuralField
        | OpTag::IntegerBitOp
        | OpTag::TrappingInteger
        | OpTag::AtomicAccess => false,
    }
}

fn destination_root(kind: &OperationKind) -> Option<&PlaceId> {
    match kind {
        OperationKind::EstablishByteSequenceLiteral { destination, .. } => Some(destination),
        _ => None,
    }
}

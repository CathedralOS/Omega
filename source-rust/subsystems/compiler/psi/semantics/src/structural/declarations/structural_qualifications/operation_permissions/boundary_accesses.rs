// Bounds the memory reads and writes of boundary calls, generated access-view accessors,
// read-only bodyless calls, and routed provider bodies.

use super::*;
use crate::descriptor_results::{DescriptorInvocationTarget, ProviderWriteEffect};

pub(super) struct BoundaryAccess {
    pub(super) operation: AccessOperation, // Effective read/write/mutation mode charged to the caller.
    pub(super) query: DescriptorContentsQuery, // Backing storage query reachable through this argument.
    pub(super) bytes: Option<ByteSequenceAccess>, // Present when the argument is a borrowed byte view.
}

/// Ordinary scalars carry no address, storage loan, or callable handle.
pub(super) fn non_address_scalar(scalar: semantic_vocabulary::ScalarType) -> bool {
    match scalar {
        semantic_vocabulary::ScalarType::UnsizedBoolean
        | semantic_vocabulary::ScalarType::BooleanBits(_)
        | semantic_vocabulary::ScalarType::IeeeFloat(_) => true,
        semantic_vocabulary::ScalarType::Integer(integer) => !integer.is_address(),
        semantic_vocabulary::ScalarType::Callable(_) => false,
    }
}

/// An element view lends any index to the provider. Only inline elements
/// can be accounted for by a single query over the entire backing.
pub(super) fn inline_view_elements(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    formal: &terminal_psi::StructuralParameterDeclaration,
    query: Option<&DescriptorContentsQuery>,
    access: terminal_psi::StructuralAccess,
) -> Option<DescriptorContentsQuery> {
    let declaration = types.find(formal.structural_type)?;
    let StructuralTypeShape::ElementView {
        element,
        access: view_access,
    } = declaration.shape
    else {
        return None;
    };
    // A slice parameter borrows the elements directly. Its access lives
    // on the parameter, whereas an owned descriptor carries its own mode.
    let declared = match (view_access, formal.access) {
        (None, terminal_psi::StructuralAccess::MutableBorrow)
            if formal.multiplicity == terminal_psi::StructuralMultiplicity::Unrestricted =>
        {
            Some(formal.access)
        }
        _ => crate::descriptor_results::descriptor_value_access_declaration(
            declaration,
            formal.multiplicity,
        ),
    };
    if (formal.access != terminal_psi::StructuralAccess::Owned && formal.access != access)
        || declared != Some(access)
        || !inline_data(types, element)
        || crate::shared_mutation_indexed(types, element, &[]) != crate::SharedMutation::None
    {
        return None;
    }
    let mut elements = query?.clone();
    elements.steps.push(DescriptorContentsStep::Element {
        element,
        selector: None,
    });
    Some(elements)
}

/// Every runtime field belongs to this storage. A descriptor, address,
/// callable, or alternate layout would need a separate backing account.
pub(super) fn inline_data(
    types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
    root: StructuralTypeId,
) -> bool {
    use crate::slot_worklist::SlotWorklist;
    use terminal_psi::StructuralRecordStorage;

    let owned_bytes = |carrier| {
        matches!(
            carrier,
            terminal_psi::ByteSequenceCarrier::BoundedOwned { .. }
        )
    };
    let Some(root_slot) = types.position(root) else {
        return false;
    };
    // Visit the root directly so even a leaf late in a large catalog needs
    // no heap storage. Backedges to it are already accounted for.
    let enqueue = |pending: &mut SlotWorklist, identity| {
        let Some(slot) = types.position(identity) else {
            return false;
        };
        if slot != root_slot {
            pending.enqueue_slot(slot);
        }
        true
    };
    let mut pending = SlotWorklist::default();
    let mut slot = root_slot;
    loop {
        let declaration = types.get(slot);
        if declaration.has_erased_lifetimes {
            return false;
        }
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) if non_address_scalar(*scalar) => {}
            StructuralTypeShape::AtomicCell(cell) if non_address_scalar(cell.scalar_type()) => {}
            StructuralTypeShape::ByteSequence(carrier) if owned_bytes(*carrier) => {}
            StructuralTypeShape::FixedArray { element, .. } => {
                if !enqueue(&mut pending, *element) {
                    return false;
                }
            }
            StructuralTypeShape::Record {
                storage: StructuralRecordStorage::Packed,
                ..
            }
            | StructuralTypeShape::Sum { .. }
            | StructuralTypeShape::Mixed { .. } => {
                for field in declaration
                    .shape
                    .fields()
                    .filter(|field| !field.relevance.is_erased())
                {
                    // Each field owns its storage even if its type is repeated.
                    if field.storage.is_some() {
                        return false;
                    }
                    if let Some(child) = field.field_type.as_structural() {
                        if !enqueue(&mut pending, child) {
                            return false;
                        }
                    } else if !field
                        .field_type
                        .scalar_type()
                        .is_some_and(non_address_scalar)
                        && !field
                            .field_type
                            .byte_sequence_carrier()
                            .is_some_and(owned_bytes)
                    {
                        return false;
                    }
                }
            }
            _ => return false,
        }
        let Some(next) = pending.pop() else {
            return true;
        };
        slot = next;
    }
}

#[test]
fn repeated_inline_fields_share_a_sparse_type_but_keep_their_storage() {
    use crate::descriptor_lifetimes::StructuralTypeIndex;
    use semantic_vocabulary::{AuthoredFieldStorage, ScalarType, StructuralFieldId};
    use terminal_psi::{
        BindingRelevance, StructuralFieldDeclaration, StructuralFieldType, StructuralMultiplicity,
        StructuralRecordStorage, StructuralTypeDeclaration, TerminalIdentityIndex,
    };

    let root = StructuralTypeId::new(1).unwrap();
    let child = StructuralTypeId::new(1u64 << 48).unwrap();
    let fields = (1..=33)
        .map(|ordinal| StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            inline_carrier: None,
            id: StructuralFieldId::new(u64::from(ordinal)).unwrap(),
            identity: TerminalIdentityIndex(ordinal),
            relevance: BindingRelevance::Relevant,
            field_type: StructuralFieldType::Structural(child),
            storage: None,
        })
        .collect();
    let declaration = |id, shape| StructuralTypeDeclaration {
        declaration_identity: Default::default(),
        id,
        identity: TerminalIdentityIndex::ABSENT,
        requires: Vec::new(),
        quotient_carrier: None,
        owns_linear_claim: false,
        no_code_affine_cleanup: true,
        multiplicity: StructuralMultiplicity::Unrestricted,
        descriptor_cleanup: false,
        has_erased_lifetimes: false,
        nominal_cleanup: None,
        scalar_restriction: None,
        shape,
    };
    let mut types = [
        declaration(
            child,
            StructuralTypeShape::PrimitiveScalar(ScalarType::BooleanBits(
                semantic_vocabulary::BooleanWidth::BYTE,
            )),
        ),
        declaration(
            root,
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            },
        ),
    ];
    let check =
        |types: &[StructuralTypeDeclaration]| inline_data(&StructuralTypeIndex::new(types), root);
    assert!(check(&types));
    types[1].shape.fields_mut().last().unwrap().storage =
        Some(AuthoredFieldStorage::Direct { byte_offset: 32 });
    assert!(!check(&types));
    types[1].shape.fields_mut().last().unwrap().relevance = BindingRelevance::Erased;
    assert!(check(&types));
    types[0].has_erased_lifetimes = true;
    assert!(!check(&types));
    assert!(!check(&types[1..]));
    types[0].has_erased_lifetimes = false;
    types[0].shape = StructuralTypeShape::FixedArray {
        element: root,
        length: terminal_psi::ArrayExtent::Literal(1),
    };
    assert!(check(&types));
}

impl Permissions<'_, '_, '_> {
    /// Pure compiler-owned run, access-view, lifecycle, and scalar primitives
    /// whose `ProviderWriteEffect::None` has already been verified by
    /// `boundary_call_write_effect`. They read their structural descriptor or
    /// profile arguments and write no caller-owned storage directly.
    pub(super) fn compiler_owned_argument_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
    ) -> Option<Vec<BoundaryAccess>> {
        let OperationKind::BoundaryCall {
            boundary,
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id) {
            return None;
        }
        let DescriptorInvocationTarget::Provider {
            effects,
            invalidates_contents: false,
            write_effect: ProviderWriteEffect::None,
            ..
        } = &call.target
        else {
            return None;
        };
        if !effects.is_empty() {
            return None;
        }
        let header = self.module.boundary_machine(*boundary)?;
        let declaration = header.declaration.as_ref()?;
        let is_read_only_compiler_primitive = matches!(
            declaration.execution,
            terminal_psi::CheckedBoundaryExecution::NumericPrimitive
                | terminal_psi::CheckedBoundaryExecution::LayoutTargetFacts
                | terminal_psi::CheckedBoundaryExecution::CoreResident(_)
                | terminal_psi::CheckedBoundaryExecution::CoreResidentPinnedFieldMut { .. }
                | terminal_psi::CheckedBoundaryExecution::CoreEach(_)
                | terminal_psi::CheckedBoundaryExecution::AccessView
        );
        if !is_read_only_compiler_primitive
            || header.attachment.is_some()
            || !header.published_service_ceiling.is_empty()
            || !header.fixed_service_reach.is_empty()
            || header.service_reach_is_installation_bound
            || !header.published_synchronous_entries.is_empty()
            || !header.reference_outputs.is_empty()
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
        {
            return None;
        }
        let is_erased_proof_transition = matches!(
            declaration.execution,
            terminal_psi::CheckedBoundaryExecution::CoreResident(
                language_core::sealed_intrinsics::CoreResidentOperation::AdoptZeroed
                    | language_core::sealed_intrinsics::CoreResidentOperation::RetirePlain
            )
        );
        let mut accesses = Vec::with_capacity(structural_arguments.len());
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            if formal.access != actual.access {
                return None;
            }
            if let Some(query) = query {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Read,
                    query: query.clone(),
                    bytes: None,
                });
            } else if !is_erased_proof_transition {
                return None;
            }
        }
        Some(accesses)
    }

    /// Generated `AccessView` field accessor boundaries (`read`, `write`,
    /// `swap`, `take`) registered in `module.access.access_view_plans`.
    /// Each accessor touches only its target view borrow (parameter 0) with the
    /// exact operation kind matching its `TerminalAccessorKind` (and reads any
    /// owned value argument at parameter 1), so `memory_query` still enforces
    /// every access policy rule on both the view and any underlying storage.
    pub(super) fn access_view_accessor_argument_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
    ) -> Option<Vec<BoundaryAccess>> {
        let OperationKind::BoundaryCall {
            boundary,
            structural_arguments,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id) {
            return None;
        }
        let DescriptorInvocationTarget::Provider {
            effects,
            write_effect,
            ..
        } = &call.target
        else {
            return None;
        };
        if !effects.is_empty() {
            return None;
        }
        let mut matching_accessors = self
            .module
            .access
            .access_view_plans
            .iter()
            .flat_map(|plan| {
                plan.fields.iter().flat_map(move |field| {
                    field
                        .operations
                        .iter()
                        .filter(move |operation| operation.boundary == *boundary)
                        .map(|operation| operation.kind)
                })
            });
        let (Some(kind), None) = (matching_accessors.next(), matching_accessors.next()) else {
            return None;
        };
        let expected_write_effect = match kind {
            terminal_psi::TerminalAccessorKind::Read => ProviderWriteEffect::None,
            terminal_psi::TerminalAccessorKind::Write
            | terminal_psi::TerminalAccessorKind::Swap
            | terminal_psi::TerminalAccessorKind::Take => ProviderWriteEffect::AccessViewWrite,
        };
        if *write_effect != expected_write_effect {
            return None;
        }
        let header = self.module.boundary_machine(*boundary)?;
        if header.attachment.is_some()
            || !header.published_service_ceiling.is_empty()
            || !header.fixed_service_reach.is_empty()
            || header.service_reach_is_installation_bound
            || !header.published_synchronous_entries.is_empty()
            || !header.reference_outputs.is_empty()
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
            || structural_arguments.is_empty()
            || structural_arguments.len() > 2
        {
            return None;
        }
        let expected_arg0_access = match kind {
            terminal_psi::TerminalAccessorKind::Read => {
                terminal_psi::StructuralAccess::SharedBorrow
            }
            terminal_psi::TerminalAccessorKind::Write
            | terminal_psi::TerminalAccessorKind::Swap
            | terminal_psi::TerminalAccessorKind::Take => {
                terminal_psi::StructuralAccess::MutableBorrow
            }
        };
        for (index, (formal, actual)) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .enumerate()
        {
            if formal.access != actual.access {
                return None;
            }
            if index == 0 && formal.access != expected_arg0_access {
                return None;
            }
            if index == 1 && formal.access != terminal_psi::StructuralAccess::Owned {
                return None;
            }
        }
        let mut accesses = Vec::with_capacity(structural_arguments.len() + 1);
        let target_query = call.argument_contents[0].clone()?;
        match kind {
            terminal_psi::TerminalAccessorKind::Read => {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Read,
                    query: target_query,
                    bytes: None,
                });
            }
            terminal_psi::TerminalAccessorKind::Write => {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Write,
                    query: target_query,
                    bytes: None,
                });
            }
            terminal_psi::TerminalAccessorKind::Swap => {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Swap,
                    query: target_query,
                    bytes: None,
                });
            }
            terminal_psi::TerminalAccessorKind::Take => {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Take,
                    query: target_query,
                    bytes: None,
                });
            }
        }
        if let Some(value_query) = call.argument_contents.get(1) {
            accesses.push(BoundaryAccess {
                operation: AccessOperation::Read,
                query: value_query.clone()?,
                bytes: None,
            });
        }
        Some(accesses)
    }

    /// A bodyless declaration (such as a generic `boundary machine` or trait
    /// requirement during generic body checking) that has no service reach, no
    /// synchronous entries, no suspension or blocking, only non-address scalar
    /// parameters, and only read-only (`SharedBorrow` with no shared mutation
    /// or embedded borrows) or owned non-borrowing structural parameters cannot
    /// mutate any caller-retained storage.
    pub(super) fn read_only_bodyless_call(
        &self,
        call: &terminal_psi::ModuleInvocationInputs<'_>,
    ) -> bool {
        if call.required_contract.is_some() {
            return false;
        }
        let Some(callee) = self.module.machine(call.callee) else {
            return false;
        };
        if !callee.blocks.is_empty()
            || callee.attachment.is_some()
            || callee.declared_service_reach.as_deref() != Some(&[])
            || !callee.published_service_ceiling.is_empty()
            || !callee.published_synchronous_entries.is_empty()
            || callee.published_may_suspend
            || callee.published_may_block
            || callee.parameters.len() != call.arguments.len()
            || !callee
                .parameters
                .iter()
                .all(|param| non_address_scalar(param.scalar_type))
            || callee.structural_parameters.len() != call.structural_arguments.len()
        {
            return false;
        }
        let types = self.analysis.type_index();
        callee
            .structural_parameters
            .iter()
            .zip(call.structural_arguments)
            .all(|(formal, actual)| {
                if formal.access != actual.access {
                    return false;
                }
                let no_borrows_or_shared_mutation = || {
                    crate::borrowed_result_leaves(
                        types,
                        formal.structural_type,
                        formal.multiplicity,
                        0,
                    )
                    .is_ok_and(|leaves| leaves.is_empty())
                        && crate::shared_mutation_indexed(types, formal.structural_type, &[])
                            == crate::SharedMutation::None
                };
                match formal.access {
                    terminal_psi::StructuralAccess::SharedBorrow => no_borrows_or_shared_mutation(),
                    terminal_psi::StructuralAccess::Owned => {
                        no_borrows_or_shared_mutation()
                            || (types.find(formal.structural_type).is_some_and(|ty| {
                                matches!(ty.shape, StructuralTypeShape::TypeParameter)
                            }) && formal
                                .qualifications
                                .iter()
                                .copied()
                                .chain(
                                    formal
                                        .projected_qualifications
                                        .iter()
                                        .chain(&formal.additional_input_qualifications)
                                        .map(|row| row.domain),
                                )
                                .all(|domain| !has_operation_rules(self.module, domain)))
                    }
                    terminal_psi::StructuralAccess::MutableBorrow
                    | terminal_psi::StructuralAccess::WriteOnlyBorrow => false,
                }
            })
    }

    /// Check a closed provider's argument accesses against their backing
    /// storage and the caller's active permissions.
    pub(super) fn closed_argument_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Option<Vec<BoundaryAccess>> {
        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id)
            || !completion_receipts.iter().all(|receipt| {
                usize::try_from(receipt.argument_index)
                    .ok()
                    .and_then(|index| structural_arguments.get(index))
                    .is_some_and(|arg| arg.access == terminal_psi::StructuralAccess::Owned)
            })
        {
            return None;
        }
        let DescriptorInvocationTarget::Provider {
            effects,
            invalidates_contents: false,
            write_effect,
            ..
        } = &call.target
        else {
            return None;
        };
        if structural_arguments.is_empty() && *write_effect != ProviderWriteEffect::None {
            return None;
        }
        let header = self.module.boundary_machine(*boundary)?;
        let declaration = header.declaration.as_ref()?;
        // Fixed core filesystem, network, process, exit, and wait/wake services
        // may interact with their host domains, while the typed call-scoped
        // operands still bound which caller storage crosses the interface.
        // Keep arbitrary services and installation-dependent reach opaque,
        // including raw memory and foreign execution authority.
        let bounded_core_reach = |services: &[semantic_vocabulary::ServiceId]| {
            services
                .iter()
                .all(|id| self.module.is_core_operand_bounded_service(*id))
        };
        let bounded_core_service = !header.published_service_ceiling.is_empty()
            && bounded_core_reach(&header.published_service_ceiling)
            && bounded_core_reach(&header.fixed_service_reach)
            && !header.service_reach_is_installation_bound;
        let has_closed_envelope = self
            .module
            .execution
            .callables
            .boundary_envelope(header.id)
            .is_some_and(|ceiling| {
                ceiling.invocations.is_empty()
                    && (ceiling.service_reach.is_empty()
                        || (bounded_core_service && bounded_core_reach(&ceiling.service_reach)))
                    && !ceiling.suspends
            });
        let has_bounded_ref_outputs = !bounded_core_service
            && has_closed_envelope
            && !header.reference_outputs.is_empty()
            && self.reference_outputs_bounded_by_inputs(header, effects);
        if (!effects.is_empty() || !header.reference_outputs.is_empty()) && !has_bounded_ref_outputs
        {
            return None;
        }
        let types = self.analysis.type_index();
        if declaration.execution != terminal_psi::CheckedBoundaryExecution::Provider
            || (declaration.source.published_may_block && !has_closed_envelope)
            || declaration.source.published_may_suspend
            || header.attachment.is_some()
            || arguments.len() != header.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&header.scalar_parameters)
                .all(|(actual, declared)| {
                    // An ordinary scalar value carries no storage loan. Its
                    // producing read remains charged at its original instruction.
                    non_address_scalar(*declared) && scalar_type(*actual) == Some(*declared)
                })
            || (!bounded_core_service
                && (!header.published_service_ceiling.is_empty()
                    || !header.fixed_service_reach.is_empty()))
            || (bounded_core_service
                && (!has_closed_envelope
                    || matches!(&header.result,
                terminal_psi::BoundaryMachineResult::Scalar(v) if !non_address_scalar(v.scalar_type))))
            || header.service_reach_is_installation_bound
            || !header.published_synchronous_entries.is_empty()
            || !header.content_guarantees.is_empty()
            || header
                .requires
                .iter()
                .any(|requirement| has_operation_rules(self.module, requirement.domain))
            || !header.membership_requires.is_empty()
            || !header.scalar_domain_requirements.is_empty()
            || !header.program_local_root_introductions.is_empty()
            || matches!(&header.result, terminal_psi::BoundaryMachineResult::Structural(result)
                if !result.qualifications.is_empty() || !result.projected_qualifications.is_empty()
                    || !has_closed_envelope || self.governed_scalars.contains(result.structural_type) || !inline_data(types, result.structural_type))
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
        {
            return None;
        }
        let read_only_reaches_none_provider = !bounded_core_service
            && *write_effect == ProviderWriteEffect::None
            && has_closed_envelope;
        let mut accesses = Vec::with_capacity(structural_arguments.len());
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            let shared_read_only_value = read_only_reaches_none_provider
                && formal.access == terminal_psi::StructuralAccess::SharedBorrow
                && crate::borrowed_result_leaves(
                    types,
                    formal.structural_type,
                    formal.multiplicity,
                    0,
                )
                .is_ok_and(|leaves| leaves.is_empty())
                && crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    == crate::SharedMutation::None;
            if formal.access != actual.access
                || (!shared_read_only_value
                    && !matches!(
                        formal.multiplicity,
                        terminal_psi::nonlinear_multiplicity_pair_pattern!()
                    ))
                || formal
                    .qualifications
                    .iter()
                    .copied()
                    .chain(
                        formal
                            .projected_qualifications
                            .iter()
                            .chain(&formal.additional_input_qualifications)
                            .map(|row| row.domain),
                    )
                    .any(|domain| has_operation_rules(self.module, domain))
                || self.governed_scalars.contains(formal.structural_type)
            {
                return None;
            }
            if let Some(elements) = inline_view_elements(
                types,
                formal,
                query.as_ref(),
                terminal_psi::StructuralAccess::SharedBorrow,
            ) {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Read,
                    query: elements,
                    bytes: None,
                });
                continue;
            }
            // A byte-view operand is a descriptor. Its data access must also
            // follow the loan back to the storage that produced this view.
            let shape = &types.find(formal.structural_type)?.shape;
            let (shared_can_write, bytes) = match shape {
                StructuralTypeShape::AtomicCell(_) => (true, None),
                StructuralTypeShape::PrimitiveScalar(scalar)
                    if !matches!(scalar, semantic_vocabulary::ScalarType::Callable(_)) =>
                {
                    (false, None)
                }
                StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => (
                    crate::shared_mutation_indexed(types, formal.structural_type, &[])
                        != crate::SharedMutation::None,
                    Some(ByteSequenceAccess::Bytes),
                ),
                _ if shared_read_only_value => (false, None),
                _ if inline_data(types, formal.structural_type) && has_closed_envelope => (
                    crate::shared_mutation_indexed(types, formal.structural_type, &[])
                        != crate::SharedMutation::None,
                    None,
                ),
                StructuralTypeShape::Record {
                    storage: terminal_psi::StructuralRecordStorage::Packed,
                    ..
                } if has_closed_envelope
                    && matches!(
                        formal.access,
                        terminal_psi::StructuralAccess::SharedBorrow
                            | terminal_psi::StructuralAccess::MutableBorrow
                    ) =>
                {
                    let container_mutable =
                        formal.access == terminal_psi::StructuralAccess::MutableBorrow;
                    if !self.push_packed_record_borrow_accesses(
                        types,
                        formal.structural_type,
                        query.clone()?,
                        container_mutable,
                        4,
                        &mut accesses,
                    ) {
                        return None;
                    }
                    continue;
                }
                _ => return None,
            };
            use terminal_psi::StructuralAccess;
            let access = match formal.access {
                StructuralAccess::SharedBorrow if !shared_can_write => AccessOperation::Read,
                StructuralAccess::WriteOnlyBorrow => AccessOperation::Write,
                _ => AccessOperation::CompoundMutation,
            };
            accesses.push(BoundaryAccess {
                operation: access,
                query: query.clone()?,
                bytes,
            });
        }
        Some(accesses)
    }

    /// Account for a closed dynamic callable (`OperationKind::CallMachine`)
    /// that reaches no services, invokes no callbacks, does not suspend, carries
    /// no claims, returns only unit or a non-address scalar, and takes only
    /// non-address scalars plus borrowed byte-slice views (`@[u8]` / `@mutable [u8]`).
    ///
    /// Emits exact per-argument `BoundaryAccess` records so the caller checks
    /// every read/write against all structural domain policies on the actual
    /// backing storage.
    pub(super) fn closed_dynamic_call_byte_slice_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Option<Vec<BoundaryAccess>> {
        let OperationKind::CallMachine {
            contract: call_contract,
            callee,
            arguments,
            structural_arguments,
            claim_transfers,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id)
            || !claim_transfers.is_empty()
            || structural_arguments.is_empty()
        {
            return None;
        }
        let Some(semantic_vocabulary::ScalarType::Callable(contract_id)) = scalar_type(*callee)
        else {
            return None;
        };
        if *call_contract != contract_id {
            return None;
        }
        let contract = self.module.execution.callables.contract(contract_id)?;
        if !contract.entry_claim_paths.is_empty()
            || !contract.result_claim_paths.is_empty()
            || !contract.envelope.service_reach.is_empty()
            || !contract.envelope.invocations.is_empty()
            || contract.envelope.suspends
            || arguments.len() != contract.scalar_parameters.len()
            || !arguments
                .iter()
                .zip(&contract.scalar_parameters)
                .all(|(actual, formal)| {
                    non_address_scalar(formal.scalar_type)
                        && scalar_type(*actual) == Some(formal.scalar_type)
                })
            || contract.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
        {
            return None;
        }
        match &contract.result {
            terminal_psi::BoundaryMachineResult::Unit => {}
            terminal_psi::BoundaryMachineResult::Scalar(value)
                if non_address_scalar(value.scalar_type) => {}
            terminal_psi::BoundaryMachineResult::Scalar(_)
            | terminal_psi::BoundaryMachineResult::Structural(_) => return None,
        }
        let types = self.analysis.type_index();
        let mut accesses = Vec::with_capacity(structural_arguments.len());
        for ((formal, actual), query) in contract
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            if formal.access != actual.access
                || !matches!(
                    formal.access,
                    terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
                || !matches!(
                    formal.multiplicity,
                    terminal_psi::nonlinear_multiplicity_pair_pattern!()
                )
                || formal
                    .qualifications
                    .iter()
                    .copied()
                    .chain(
                        formal
                            .projected_qualifications
                            .iter()
                            .chain(&formal.additional_input_qualifications)
                            .map(|row| row.domain),
                    )
                    .any(|domain| has_operation_rules(self.module, domain))
                || self.governed_scalars.contains(formal.structural_type)
            {
                return None;
            }
            let shape = &types.find(formal.structural_type)?.shape;
            let StructuralTypeShape::ByteSequence(carrier) = shape else {
                return None;
            };
            if !carrier.is_borrowed() {
                return None;
            }
            let shared_can_write =
                crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    != crate::SharedMutation::None;
            let access_operation = match formal.access {
                terminal_psi::StructuralAccess::SharedBorrow if !shared_can_write => {
                    AccessOperation::Read
                }
                terminal_psi::StructuralAccess::WriteOnlyBorrow => AccessOperation::Write,
                terminal_psi::StructuralAccess::SharedBorrow
                | terminal_psi::StructuralAccess::MutableBorrow
                | terminal_psi::StructuralAccess::Owned => AccessOperation::CompoundMutation,
            };
            accesses.push(BoundaryAccess {
                operation: access_operation,
                query: query.clone()?,
                bytes: Some(ByteSequenceAccess::Bytes),
            });
        }
        Some(accesses)
    }

    /// For a closed provider without unsafe reach, account for every input
    /// at the caller. Plain owned or shared values contribute reads. A mutable
    /// slice of inline elements contributes a read and write to its backing.
    pub(super) fn non_unsafe_boundary_accesses(
        &self,
        operation: &Operation,
        call: &crate::descriptor_results::DescriptorInvocation,
        scalar_type: impl Fn(semantic_vocabulary::ValueId) -> Option<semantic_vocabulary::ScalarType>,
    ) -> Option<Vec<BoundaryAccess>> {
        use semantic_vocabulary::dependency_reach::UnsafeAtom::{
            BorrowMutabilityUpgrade, ForeignCodeExecution, RawMemoryRead, RawMemoryWrite,
        };

        let OperationKind::BoundaryCall {
            boundary,
            arguments,
            structural_arguments,
            completion_receipts,
            ..
        } = &operation.kind
        else {
            return None;
        };
        if call.owner != terminal_psi::InvocationOwner::Operation(operation.id)
            || !completion_receipts.iter().all(|receipt| {
                usize::try_from(receipt.argument_index)
                    .ok()
                    .and_then(|index| structural_arguments.get(index))
                    .is_some_and(|arg| arg.access == terminal_psi::StructuralAccess::Owned)
            })
        {
            return None;
        }
        let DescriptorInvocationTarget::Provider {
            effects,
            invalidates_contents: false,
            ..
        } = &call.target
        else {
            return None;
        };
        let header = self.module.boundary_machine(*boundary)?;
        let declaration = header.declaration.as_ref()?;
        let has_bounded_ref_outputs = !header.reference_outputs.is_empty()
            && self.reference_outputs_bounded_by_inputs(header, effects);
        if (!effects.is_empty() || !header.reference_outputs.is_empty()) && !has_bounded_ref_outputs
        {
            return None;
        }
        let has_unsafe_service = |services: &[semantic_vocabulary::ServiceId]| {
            [
                RawMemoryRead,
                RawMemoryWrite,
                BorrowMutabilityUpgrade,
                ForeignCodeExecution,
            ]
            .iter()
            .any(|atom| {
                self.module
                    .core_unsafe_service(*atom)
                    .ok()
                    .is_some_and(|row| {
                        super::sorted_index_by_u64_id(services, row.id.get(), |id| id.get())
                            .is_some()
                    })
            })
        };
        let closed_non_unsafe_envelope = self
            .module
            .execution
            .callables
            .boundary_envelope(header.id)
            .is_some_and(|ceiling| {
                ceiling.invocations.is_empty()
                    && !ceiling.suspends
                    && !has_unsafe_service(&ceiling.service_reach)
            });
        if declaration.execution != terminal_psi::CheckedBoundaryExecution::Provider
            || declaration.source.published_may_suspend
            || !closed_non_unsafe_envelope
            || header.attachment.is_some()
            || header.service_reach_is_installation_bound
            || has_unsafe_service(&header.published_service_ceiling)
            || has_unsafe_service(&header.fixed_service_reach)
            || !header.published_synchronous_entries.is_empty()
            || !header.content_guarantees.is_empty()
            || header
                .requires
                .iter()
                .any(|requirement| has_operation_rules(self.module, requirement.domain))
            || !header.membership_requires.is_empty()
            || !header.scalar_domain_requirements.is_empty()
            || !header.program_local_root_introductions.is_empty()
            || arguments.len() != header.scalar_parameters.len()
            || header.structural_parameters.len() != structural_arguments.len()
            || structural_arguments.len() != call.argument_contents.len()
        {
            return None;
        }
        let types = self.analysis.type_index();
        let has_mutable_input = header
            .structural_parameters
            .iter()
            .any(|formal| formal.access == terminal_psi::StructuralAccess::MutableBorrow);
        if has_mutable_input && !call.native_address_arguments.is_empty() {
            return None;
        }
        let ungoverned_result = match &header.result {
            terminal_psi::BoundaryMachineResult::Unit => true,
            terminal_psi::BoundaryMachineResult::Scalar(v) => non_address_scalar(v.scalar_type),
            terminal_psi::BoundaryMachineResult::Structural(result) => {
                result
                    .qualifications
                    .iter()
                    .copied()
                    .chain(result.projected_qualifications.iter().map(|row| row.domain))
                    .all(|domain| !has_operation_rules(self.module, domain))
                    && (!has_mutable_input || inline_data(types, result.structural_type))
                    && !self.governed_scalars.contains(result.structural_type)
                    && crate::borrowed_result_leaves(
                        types,
                        result.structural_type,
                        result.multiplicity,
                        0,
                    )
                    .is_ok_and(|leaves| leaves.is_empty())
            }
        };
        if !ungoverned_result
            || !arguments
                .iter()
                .zip(&header.scalar_parameters)
                .all(|(actual, declared)| {
                    non_address_scalar(*declared) && scalar_type(*actual) == Some(*declared)
                })
        {
            return None;
        }
        let mut accesses = Vec::with_capacity(structural_arguments.len());
        for ((formal, actual), query) in header
            .structural_parameters
            .iter()
            .zip(structural_arguments)
            .zip(&call.argument_contents)
        {
            let domain_allows_shared_read = |domain: semantic_vocabulary::StructuralDomainId| {
                !has_operation_rules(self.module, domain)
                    || (formal.access == terminal_psi::StructuralAccess::SharedBorrow
                        && self.module.structural_domain(domain).is_some_and(|decl| {
                            decl.access_policy.as_ref().is_some_and(|policy| {
                                policy.readers.is_empty()
                                    && policy.observations.is_empty()
                                    && policy.reach.services().len() == 0
                            })
                        }))
            };
            if formal.access != actual.access
                || !matches!(
                    formal.access,
                    terminal_psi::StructuralAccess::Owned
                        | terminal_psi::StructuralAccess::SharedBorrow
                        | terminal_psi::StructuralAccess::MutableBorrow
                )
                || !formal
                    .qualifications
                    .iter()
                    .copied()
                    .chain(
                        formal
                            .projected_qualifications
                            .iter()
                            .chain(&formal.additional_input_qualifications)
                            .map(|row| row.domain),
                    )
                    .all(domain_allows_shared_read)
                || self.governed_scalars.contains(formal.structural_type)
            {
                return None;
            }
            if formal.access == terminal_psi::StructuralAccess::MutableBorrow {
                // Each view lends its entire backing. Check both reads and
                // writes there, including through helpers and subslices.
                match &types.find(formal.structural_type)?.shape {
                    StructuralTypeShape::ByteSequence(
                        terminal_psi::ByteSequenceCarrier::BorrowedView {
                            access: None | Some(terminal_psi::StructuralAccess::MutableBorrow),
                        },
                    ) if formal.multiplicity
                        == terminal_psi::StructuralMultiplicity::Unrestricted =>
                    {
                        accesses.push(BoundaryAccess {
                            operation: AccessOperation::CompoundMutation,
                            query: query.clone()?,
                            bytes: Some(ByteSequenceAccess::Bytes),
                        });
                        continue;
                    }
                    _ if inline_data(types, formal.structural_type) => {
                        accesses.push(BoundaryAccess {
                            operation: AccessOperation::CompoundMutation,
                            query: query.clone()?,
                            bytes: None,
                        });
                        continue;
                    }
                    StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                        ..
                    } => {
                        if !self.push_packed_record_borrow_accesses(
                            types,
                            formal.structural_type,
                            query.clone()?,
                            true,
                            4,
                            &mut accesses,
                        ) {
                            return None;
                        }
                        continue;
                    }
                    _ => {
                        let elements =
                            inline_view_elements(types, formal, query.as_ref(), formal.access)?;
                        accesses.push(BoundaryAccess {
                            operation: AccessOperation::CompoundMutation,
                            query: elements,
                            bytes: None,
                        });
                        continue;
                    }
                }
            }
            let is_sealed_readonly_address_handle = formal.access
                == terminal_psi::StructuralAccess::SharedBorrow
                && crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    == crate::SharedMutation::None
                && types.find(formal.structural_type).is_some_and(|decl| {
                    let StructuralTypeShape::Record {
                        storage: terminal_psi::StructuralRecordStorage::Packed,
                        fields,
                    } = &decl.shape
                    else {
                        return false;
                    };
                    let mut live_fields =
                        fields.iter().filter(|field| !field.relevance.is_erased());
                    let Some(single_field) = live_fields.next() else {
                        return false;
                    };
                    live_fields.next().is_none()
                        && matches!(
                            single_field.field_type,
                            terminal_psi::StructuralFieldType::Scalar(
                                semantic_vocabulary::ScalarType::Integer(integer)
                            ) if integer.is_address()
                        )
                })
                && formal.qualifications.iter().any(|&domain_id| {
                    self.module
                        .structural_domain(domain_id)
                        .is_some_and(|decl| {
                            decl.access_policy.as_ref().is_some_and(|policy| {
                                policy.issuance.is_some()
                                    && policy.readers.is_empty()
                                    && policy.observations.is_empty()
                                    && policy.reach.services().len() == 0
                                    && policy.writers.iter().any(|((node, path), callers)| {
                                        *node == policy.schema.root()
                                            && path.as_deref() == Some(&[])
                                            && callers.is_empty()
                                    })
                            })
                        })
                });
            if is_sealed_readonly_address_handle {
                accesses.push(BoundaryAccess {
                    operation: AccessOperation::Read,
                    query: query.clone()?,
                    bytes: None,
                });
                continue;
            }
            if has_mutable_input && !inline_data(types, formal.structural_type) {
                if crate::shared_mutation_indexed(types, formal.structural_type, &[])
                    == crate::SharedMutation::None
                    && self.push_packed_record_borrow_accesses(
                        types,
                        formal.structural_type,
                        query.clone()?,
                        false,
                        4,
                        &mut accesses,
                    )
                {
                    continue;
                }
                return None;
            }
            let shape = &types.find(formal.structural_type)?.shape;
            let bytes = match shape {
                StructuralTypeShape::ByteSequence(carrier) if carrier.is_borrowed() => {
                    if crate::shared_mutation_indexed(types, formal.structural_type, &[])
                        != crate::SharedMutation::None
                    {
                        return None;
                    }
                    Some(ByteSequenceAccess::Bytes)
                }
                _ => {
                    if !crate::borrowed_result_leaves(
                        types,
                        formal.structural_type,
                        formal.multiplicity,
                        0,
                    )
                    .is_ok_and(|leaves| leaves.is_empty())
                        || crate::shared_mutation_indexed(types, formal.structural_type, &[])
                            != crate::SharedMutation::None
                    {
                        return None;
                    }
                    None
                }
            };
            accesses.push(BoundaryAccess {
                operation: AccessOperation::Read,
                query: query.clone()?,
                bytes,
            });
        }
        Some(accesses)
    }

    /// Reference outputs on a closed, non-unsafe provider are bounded by the
    /// call's own arguments when every output writes only into a field path of
    /// a `MutableBorrow` packed-record parameter and every lifetime dependency
    /// originates from an input parameter of the same call (without upgrading
    /// a shared borrow into a mutable one).
    pub(super) fn reference_outputs_bounded_by_inputs(
        &self,
        header: &terminal_psi::BoundaryMachineDeclaration,
        effects: &[crate::descriptor_results::DescriptorStoredEffect],
    ) -> bool {
        use terminal_psi::{
            BoundaryLifetimeDependency, BoundaryReferenceDestination, StructuralAccess,
            StructuralRecordStorage,
        };

        let types = self.analysis.type_index();
        let param_is_mutable_packed_record = |param_index: usize| {
            header
                .structural_parameters
                .get(param_index)
                .is_some_and(|formal| {
                    formal.access == StructuralAccess::MutableBorrow
                        && types.find(formal.structural_type).is_some_and(|decl| {
                            matches!(
                                decl.shape,
                                StructuralTypeShape::Record {
                                    storage: StructuralRecordStorage::Packed,
                                    ..
                                }
                            )
                        })
                })
        };
        if !effects
            .iter()
            .all(|effect| param_is_mutable_packed_record(effect.parameter))
        {
            return false;
        }
        header.reference_outputs.iter().all(|output| {
            let BoundaryReferenceDestination::Parameter(pos) = output.destination;
            let Ok(param_index) = usize::try_from(pos) else {
                return false;
            };
            if output.path.is_empty() || !param_is_mutable_packed_record(param_index) {
                return false;
            }
            output.dependencies.iter().all(|dep| {
                let (arg_index, dep_access) = match dep {
                    BoundaryLifetimeDependency::Referent {
                        argument_index,
                        access,
                    }
                    | BoundaryLifetimeDependency::Stored {
                        argument_index,
                        access,
                        ..
                    } => (*argument_index, *access),
                };
                let Ok(dep_idx) = usize::try_from(arg_index) else {
                    return false;
                };
                header.structural_parameters.get(dep_idx).is_some()
                    && (output.access != StructuralAccess::MutableBorrow
                        || dep_access == StructuralAccess::MutableBorrow)
            })
        })
    }

    /// Account for a packed record passed by borrow to a closed non-unsafe
    /// provider when its fields are inline data and/or borrowed byte or
    /// inline-element views. Checks the record storage itself and projects
    /// every borrowed view field so caller access policies still apply to
    /// every backing slice.
    pub(super) fn push_packed_record_borrow_accesses(
        &self,
        types: &crate::descriptor_lifetimes::StructuralTypeIndex<'_>,
        record_type: StructuralTypeId,
        root_query: DescriptorContentsQuery,
        container_mutable: bool,
        depth: usize,
        accesses: &mut Vec<BoundaryAccess>,
    ) -> bool {
        use crate::descriptor_lifetimes::DescriptorPathSegment;
        use terminal_psi::{
            ByteSequenceCarrier, StructuralAccess, StructuralFieldType, StructuralRecordStorage,
        };

        if self.governed_scalars.contains(record_type) {
            return false;
        }
        let Some(declaration) = types.find(record_type) else {
            return false;
        };
        let root_shared_mut =
            crate::shared_mutation_indexed(types, record_type, &[]) != crate::SharedMutation::None;
        let root_op = if container_mutable || root_shared_mut {
            AccessOperation::CompoundMutation
        } else {
            AccessOperation::Read
        };
        accesses.push(BoundaryAccess {
            operation: root_op,
            query: root_query.clone(),
            bytes: None,
        });

        let check_fields = |base_query: &DescriptorContentsQuery,
                            fields: &[terminal_psi::StructuralFieldDeclaration],
                            accesses: &mut Vec<BoundaryAccess>|
         -> bool {
            let push_byte_view = |carrier: ByteSequenceCarrier,
                                  field_id: semantic_vocabulary::StructuralFieldId,
                                  accesses: &mut Vec<BoundaryAccess>|
             -> bool {
                if !carrier.is_borrowed() {
                    return matches!(carrier, ByteSequenceCarrier::BoundedOwned { .. });
                }
                let op = match carrier {
                    ByteSequenceCarrier::BorrowedView {
                        access: Some(StructuralAccess::MutableBorrow),
                    } if container_mutable => AccessOperation::CompoundMutation,
                    ByteSequenceCarrier::BorrowedView { access: None } if container_mutable => {
                        AccessOperation::CompoundMutation
                    }
                    _ if carrier.is_shared_readable_view() => AccessOperation::Read,
                    _ => return false,
                };
                let mut field_query = base_query.clone();
                field_query.steps.push(DescriptorContentsStep::Address(
                    DescriptorPathSegment::Field(field_id),
                ));
                accesses.push(BoundaryAccess {
                    operation: op,
                    query: field_query,
                    bytes: Some(ByteSequenceAccess::Bytes),
                });
                true
            };

            for field in fields.iter().filter(|field| !field.relevance.is_erased()) {
                if field.storage.is_some() {
                    return false;
                }
                match &field.field_type {
                    StructuralFieldType::ByteSequence(carrier) => {
                        if !push_byte_view(*carrier, field.id, accesses) {
                            return false;
                        }
                    }
                    StructuralFieldType::Structural(child) => {
                        if self.governed_scalars.contains(*child) {
                            return false;
                        }
                        if inline_data(types, *child) {
                            if !container_mutable
                                && crate::shared_mutation_indexed(types, *child, &[])
                                    != crate::SharedMutation::None
                            {
                                return false;
                            }
                            continue;
                        }
                        let Some(child_decl) = types.find(*child) else {
                            return false;
                        };
                        match &child_decl.shape {
                            StructuralTypeShape::ByteSequence(carrier) => {
                                if !push_byte_view(*carrier, field.id, accesses) {
                                    return false;
                                }
                            }
                            StructuralTypeShape::ElementView {
                                element,
                                access: view_access,
                            } => {
                                if self.governed_scalars.contains(*element)
                                    || !inline_data(types, *element)
                                    || crate::shared_mutation_indexed(types, *element, &[])
                                        != crate::SharedMutation::None
                                {
                                    return false;
                                }
                                let op = match view_access {
                                    Some(StructuralAccess::MutableBorrow) if container_mutable => {
                                        AccessOperation::CompoundMutation
                                    }
                                    None | Some(StructuralAccess::SharedBorrow) => {
                                        AccessOperation::Read
                                    }
                                    _ => return false,
                                };
                                let mut elem_query = base_query.clone();
                                elem_query.steps.push(DescriptorContentsStep::Address(
                                    DescriptorPathSegment::Field(field.id),
                                ));
                                elem_query.steps.push(DescriptorContentsStep::Element {
                                    element: *element,
                                    selector: None,
                                });
                                accesses.push(BoundaryAccess {
                                    operation: op,
                                    query: elem_query,
                                    bytes: None,
                                });
                            }
                            StructuralTypeShape::Record {
                                storage: StructuralRecordStorage::Packed,
                                ..
                            }
                            | StructuralTypeShape::Sum { .. }
                                if depth > 0 =>
                            {
                                let mut field_query = base_query.clone();
                                field_query.steps.push(DescriptorContentsStep::Address(
                                    DescriptorPathSegment::Field(field.id),
                                ));
                                if !self.push_packed_record_borrow_accesses(
                                    types,
                                    *child,
                                    field_query,
                                    container_mutable,
                                    depth - 1,
                                    accesses,
                                ) {
                                    return false;
                                }
                            }
                            _ => return false,
                        }
                    }
                    _ => {
                        if !field
                            .field_type
                            .scalar_type()
                            .is_some_and(non_address_scalar)
                        {
                            return false;
                        }
                    }
                }
            }
            true
        };

        match &declaration.shape {
            StructuralTypeShape::Record {
                fields,
                storage: StructuralRecordStorage::Packed,
            } => check_fields(&root_query, fields, accesses),
            StructuralTypeShape::Sum { cases } if depth > 0 => {
                for case in cases {
                    let mut case_query = root_query.clone();
                    case_query.steps.push(DescriptorContentsStep::Address(
                        DescriptorPathSegment::Case(case.id),
                    ));
                    if !check_fields(&case_query, &case.fields, accesses) {
                        return false;
                    }
                }
                true
            }
            _ => false,
        }
    }
}

type ProviderBodies = Vec<(semantic_vocabulary::BoundaryMachineId, MachineId)>;

/// Select a concrete checked body only for requirements that participate in a
/// memory-access rule. The call must still delegate its actual arguments.
pub(super) fn routed_provider_bodies(
    module: &TerminalModule,
    review_members: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
) -> (ProviderBodies, ProviderBodies) {
    let mut authorized: Vec<_> = module
        .types
        .structural_domains
        .iter()
        .filter_map(|domain| domain.access_policy.as_ref())
        .chain(
            module
                .types
                .scalar_qualifications
                .domains
                .iter()
                .filter_map(|domain| domain.access_policy.as_ref()),
        )
        .filter(|policy| policy.has_operation_rules())
        .flat_map(|policy| {
            policy
                .readers
                .iter()
                .chain(&policy.writers)
                .flat_map(|(_, callers)| callers)
                .chain(policy.issuance.iter().flatten())
        })
        .filter_map(|(_, route)| match route {
            StructuralEstablishmentRoute::BoundaryRequirement {
                declaration,
                requirement_identity,
            } => Some((declaration, *requirement_identity)),
            _ => None,
        })
        .collect();
    if authorized.is_empty() {
        return (Vec::new(), Vec::new());
    }
    authorized.sort_unstable();
    authorized.dedup();
    // A descriptor or native address makes the body independently callable.
    // Decline delegated permission until every such call is represented.
    let mut separately_callable = arena::IdSet::<MachineId>::new();
    for descriptor in &module.execution.callables.descriptors {
        separately_callable.insert(descriptor.machine);
    }
    for machine in &module.machines {
        for operation in machine.operations() {
            if let OperationKind::MachineAddress { machine } = &operation.kind {
                separately_callable.insert(*machine);
            }
        }
    }
    let mut routed = Vec::new();
    let mut reviewed = Vec::new();
    for header in &module.interfaces.boundary_machines {
        let Some(declaration) = &header.declaration else {
            continue;
        };
        if !super::sorted_contains(&authorized, &(&declaration.source.state, header.identity)) {
            continue;
        }
        let eligible = |body: MachineId| {
            !separately_callable.contains(body)
                && !module
                    .interfaces
                    .provider_candidates
                    .iter()
                    .any(|row| row.candidate == body && row.boundary != header.id)
                && !module.interfaces.provider_exports.iter().any(|export| {
                    export
                        .members
                        .iter()
                        .any(|member| member.machine == body && member.boundary != header.id)
                })
        };
        // An inventory has no dispatch decision. Only a unique, uncalled
        // realization may receive its requirement's own formal inputs.
        if module.entry.is_none() {
            reviewed.extend(
                review_members
                    .iter()
                    .copied()
                    .filter(|&(boundary, body)| boundary == header.id && eligible(body)),
            );
        }
        let Some(bodies) =
            crate::descriptor_results::boundary_calls::selected_checked_provider_bodies(
                module, header,
            )
        else {
            continue;
        };
        // An unaccounted entry into even one selected body leaves the
        // requirement open. Check all targets before delegating its inputs.
        if bodies.iter().any(|&body| !eligible(body)) {
            continue;
        }
        routed.extend(bodies.into_iter().map(|body| (header.id, body)));
    }
    if routed.len() > 1 {
        routed.sort_unstable();
    }
    (routed, reviewed)
}

// Every target selected for this public requirement must satisfy the same
// access judgment on the actual inputs to this invocation.
pub(super) fn routed_bodies(
    routed: &[(semantic_vocabulary::BoundaryMachineId, MachineId)],
    boundary: semantic_vocabulary::BoundaryMachineId,
) -> Option<&[(semantic_vocabulary::BoundaryMachineId, MachineId)]> {
    let range = super::equal_range_bounds_by_key(routed, &boundary, |(id, _)| *id);
    (!range.is_empty()).then_some(&routed[range])
}

/// During source checking, the generated refinement entry directly calls the
/// proposed implementation under the public inputs. An artifact never receives
/// these source-only proof contexts. A normal call cannot use this judgment.
pub(super) fn witnessed_requirement(
    module: &TerminalModule,
    source_witnesses: &[terminal_psi::ClosedConformanceApplication],
    caller: MachineId,
    callee: MachineId,
) -> Option<PublicRequirement> {
    let [witness] = source_witnesses else {
        return None;
    };
    let [row] = witness.rows.as_slice() else {
        return None;
    };
    let [realization] = witness.realization_callables.as_slice() else {
        return None;
    };
    let entry = module.machine(caller)?;
    let body = module.machine(callee)?.declaration.as_ref()?;
    if module.entry != Some(TargetMachineCallable::Machine(caller))
        || entry.declaration.is_some()
        || witness.owner != callee
        || realization.callable != TargetMachineCallable::Machine(callee)
        || realization.source_callable_identity != body.callable
        || row.realization_callable_identity != Some(body.callable)
        || row.realization_identity != body.callable
        || row.requirement_identity != row.public_requirement_identity
    {
        return None;
    }
    let mut calls = entry.module_invocations();
    let forwarding = calls.next()?.inputs;
    if calls.next().is_some()
        || forwarding.callee != callee
        || forwarding.required_contract.is_some()
    {
        return None;
    }
    Some(PublicRequirement::SourceWitness {
        entry: caller,
        callable: row.public_requirement_identity,
        declaration: row.requirement_declaration.identity(),
    })
}

/// The generated source witness moves an owned formal into a fresh argument
/// home. The boundary receives that exact home. Require the original whole
/// formal and a single use at the authenticated forwarding call.
pub(super) fn witness_supplies_root(
    entry: &TerminalMachine,
    ordinal: usize,
    root: PlaceId,
) -> bool {
    let Some(formal) = entry.structural_parameters.get(ordinal) else {
        return false;
    };
    if formal.place == root {
        return true;
    }
    let Some(forward) = entry.module_invocations().next() else {
        return false;
    };
    let Some(actual) = forward.inputs.structural_arguments.get(ordinal) else {
        return false;
    };
    if formal.access != terminal_psi::StructuralAccess::Owned
        || actual.access != formal.access
        || actual.place != root
        || !actual.path.is_empty()
    {
        return false;
    }
    let mut from_formal = false;
    for block in &entry.blocks {
        for operation in &block.operations {
            if matches!(&operation.result, terminal_psi::OperationResult::Structural(result)
                if result.place == root && result.structural_type == formal.structural_type)
                && matches!(&operation.kind, OperationKind::MoveStructuralValue {source}
                    if source.place == formal.place && source.access == formal.access && source.path.is_empty())
            {
                from_formal = true;
            }
            if forward.site != semantic_vocabulary::InvocationSite::Operation(operation.id) {
                let mut other_use = false;
                operation.kind.clone().map_structural_uses(&mut |place| {
                    other_use |= place == root;
                    place
                });
                if other_use {
                    return false;
                }
            }
        }
        if forward.site
            != semantic_vocabulary::InvocationSite::InvokeNoNormal(block.terminator.edge())
            && terminator_uses_place(&block.terminator, root)
        {
            return false;
        }
    }
    from_formal
}

fn terminator_uses_place(terminator: &terminal_psi::Terminator, target: PlaceId) -> bool {
    match terminator {
        terminal_psi::Terminator::Jump {
            structural_arguments,
            ..
        }
        | terminal_psi::Terminator::InvokeNoNormal {
            structural_arguments,
            ..
        }
        | terminal_psi::Terminator::ExternalCompletion {
            structural_arguments,
            ..
        } => structural_arguments
            .iter()
            .any(|argument| argument.place == target),
        terminal_psi::Terminator::Conditional {
            when_true,
            when_false,
            ..
        } => [when_true, when_false].into_iter().any(|edge| {
            edge.structural_arguments
                .iter()
                .any(|argument| argument.place == target)
        }),
        terminal_psi::Terminator::StructuralCase { source, cases, .. } => {
            *source == target
                || cases.iter().any(|case| {
                    case.structural_arguments
                        .iter()
                        .any(|argument| argument.place == target)
                })
        }
        terminal_psi::Terminator::ReturnStructural { source, .. }
        | terminal_psi::Terminator::EliminateEmpty { source, .. } => *source == target,
        terminal_psi::Terminator::PrivilegeExit {
            restored_registers: Some(argument),
            ..
        } => argument.place == target,
        terminal_psi::Terminator::Return { .. }
        | terminal_psi::Terminator::ReturnUnit { .. }
        | terminal_psi::Terminator::Crash { .. }
        | terminal_psi::Terminator::PrivilegeExit {
            restored_registers: None,
            ..
        } => false,
    }
}

//! Retain source-site order and quoted bytes before the working body is dropped.

use std::sync::Arc;

use crate::target_lowering::dense_id_map::{DenseIdMap, DenseIdSet};
use abstract_operations::{
    AbstractFunction, AbstractOperation as Operation, AbstractOperationPlan,
};
use calling_conventions::terminal_layout::StructuralLayouts;
use operation_evidence::provenance::PsiProvenance;
use semantic_vocabulary::{
    ClosedScalarType, IeeeFloatFormat, IeeeFloatValue, IntegerCarrier, IntegerValue, MachineId,
    OperationId, PlaceId, StructuralTypeId, ValueId,
};
use target_vocabulary::{NativeByteLiteral, NativeFunctionPublication, NativePublicationFacts};
use terminal_psi::{
    ByteSequenceCarrier, StructuralAccess, StructuralTypeShape,
    TerminalAffineCleanupAction as CleanupAction,
};

pub fn capture_source_publication(
    plan: &AbstractOperationPlan,
) -> Result<NativePublicationFacts, String> {
    let layouts = StructuralLayouts::new(plan.structural_types.as_slice()).ok();
    let escape_facts = analyze_shared_borrow_escapes(plan);
    let mut functions = Vec::with_capacity(plan.functions.len());
    for function in &plan.functions {
        let constants = scalar_constant_definitions(function);
        let count = function
            .blocks
            .iter()
            .try_fold(0usize, |count, block| {
                count.checked_add(block.operations.len())
            })
            .ok_or("publication operation count overflows")?;
        let operation_count = u32::try_from(count)
            .map_err(|_| "publication operation count exceeds its wire range")?;
        let mut sites = Vec::with_capacity(count);
        let mut byte_literals = Vec::new();
        let mut call_targets = Vec::new();
        for (ordinal, operation) in function.operations().enumerate() {
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "publication source ordinal exceeds its wire range")?;
            if let Some(identity) = operation.psi_operation() {
                sites.push((PsiProvenance::Operation(identity), ordinal));
            } else {
                let before = sites.len();
                for (edge, _) in operation.cleanup_rosters() {
                    sites.push((PsiProvenance::Edge(edge), ordinal));
                }
                if sites.len() == before {
                    let edge = match operation {
                        Operation::InvokeNoNormal { psi_edge, .. }
                        | Operation::ExternalCompletion { psi_edge, .. }
                        | Operation::EliminateEmpty { psi_edge, .. }
                        | Operation::Crash { psi_edge, .. }
                        | Operation::PrivilegeExit { psi_edge, .. } => *psi_edge,
                        _ => return Err("publication operation has no semantic occurrence".into()),
                    };
                    sites.push((PsiProvenance::Edge(edge), ordinal));
                }
            }
            if let Operation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                bytes,
                ..
            } = operation
            {
                byte_literals.push(NativeByteLiteral {
                    operation: *psi_operation,
                    place: place.id,
                    alignment: 1,
                    bytes: Arc::from(bytes.as_slice()),
                });
            } else if let Some(literal) = constant_scalar_array_literal(
                plan,
                function,
                layouts.as_ref(),
                constants.as_ref(),
                &escape_facts,
                operation,
            ) {
                byte_literals.push(literal);
            }
            if let Operation::CallStructural {
                psi_operation,
                callee,
                ..
            } = operation
            {
                call_targets.push((*psi_operation, *callee));
            }
        }
        sites.sort_unstable_by_key(|row| row.0);
        // A conditional or case dispatch may repeat one edge within that same
        // source operation. Reusing it at another ordinal remains an error.
        sites.dedup();
        byte_literals.sort_unstable_by_key(|row| row.operation);
        call_targets.sort_unstable_by_key(|row| row.0);
        functions.push(NativeFunctionPublication {
            machine: function.machine,
            operation_count,
            sites,
            byte_literals,
            call_targets,
        });
    }
    let catalogs = target_vocabulary::NativeCodeCatalogs::seal(plan.callables.clone())
        .map_err(|error| format!("publication code catalogs cannot be encoded: {error}"))?;
    NativePublicationFacts::seal(functions, catalogs).map_err(str::to_owned)
}

pub(crate) fn verify_source_publication(
    plan: &AbstractOperationPlan,
    facts: &NativePublicationFacts,
) -> Result<(), &'static str> {
    if facts.code_catalogs().callables() != &plan.callables {
        return Err("publication code catalogs differ from their source");
    }
    if plan.functions.len() != facts.functions().len() {
        return Err("publication function roster differs from its source");
    }
    let layouts = StructuralLayouts::new(plan.structural_types.as_slice()).ok();
    let escape_facts = analyze_shared_borrow_escapes(plan);
    for (source, current) in plan.functions.iter().zip(facts.functions()) {
        let constants = scalar_constant_definitions(source);
        let operations = source.operations().collect::<Vec<_>>();
        if source.machine != current.machine
            || usize::try_from(current.operation_count).ok() != Some(operations.len())
        {
            return Err("publication function or operation count differs from its source");
        }
        let mut expected_site_count = 0usize;
        let mut expected_literal_count = 0usize;
        let mut expected_call_count = 0usize;
        let mut edges = Vec::new();
        for (ordinal, &operation) in operations.iter().enumerate() {
            let ordinal = u32::try_from(ordinal)
                .map_err(|_| "publication source ordinal exceeds its wire range")?;
            edges.clear();
            if let Operation::CallStructural {
                psi_operation,
                callee,
                ..
            } = operation
            {
                if current.call_target(*psi_operation) != Some(*callee) {
                    return Err("publication call differs from its exact source target");
                }
                expected_call_count += 1;
            }
            if let Some(identity) = operation.psi_operation() {
                if current.ordinal(PsiProvenance::Operation(identity)) != Some(ordinal) {
                    return Err("publication operation site differs from its source ordinal");
                }
                expected_site_count += 1;
            } else {
                match operation {
                    abstract_operations::return_or_return_unit_pattern!(psi_edge, ..)
                    | Operation::ReturnStructural { psi_edge, .. }
                    | Operation::Jump { psi_edge, .. }
                    | Operation::InvokeNoNormal { psi_edge, .. }
                    | Operation::ExternalCompletion { psi_edge, .. }
                    | Operation::EliminateEmpty { psi_edge, .. }
                    | Operation::Crash { psi_edge, .. }
                    | Operation::PrivilegeExit { psi_edge, .. } => edges.push(*psi_edge),
                    Operation::Conditional {
                        when_true,
                        when_false,
                        ..
                    } => {
                        edges.extend([when_true.psi_edge, when_false.psi_edge]);
                    }
                    Operation::StructuralCase { cases, .. } => {
                        edges.extend(cases.iter().map(|case| case.psi_edge));
                    }
                    _ => return Err("source operation has no publication occurrence"),
                }
                edges.sort_unstable();
                edges.dedup();
                for edge in &edges {
                    if current.ordinal(PsiProvenance::Edge(*edge)) != Some(ordinal) {
                        return Err("publication edge site differs from its source ordinal");
                    }
                }
                expected_site_count += edges.len();
            }
            if let Operation::EstablishByteSequenceLiteral {
                psi_operation,
                place,
                bytes,
                ..
            } = operation
            {
                let row = current
                    .byte_literal(*psi_operation)
                    .ok_or("publication literal is missing from its source occurrence")?;
                if row.place != place.id
                    || row.alignment != 1
                    || row.bytes.as_ref() != bytes.as_slice()
                {
                    return Err("publication literal differs from its source place or bytes");
                }
                expected_literal_count += 1;
            } else if let Some(expected) = constant_scalar_array_literal(
                plan,
                source,
                layouts.as_ref(),
                constants.as_ref(),
                &escape_facts,
                operation,
            ) {
                let row = current
                    .byte_literal(expected.operation)
                    .ok_or("publication literal is missing from its source occurrence")?;
                if row != &expected {
                    return Err("publication literal differs from its source place or bytes");
                }
                expected_literal_count += 1;
            }
        }
        if expected_site_count != current.sites.len()
            || expected_literal_count != current.byte_literals.len()
        {
            return Err("publication adds or drops a source site or literal");
        }
        if expected_call_count != current.call_targets.len() {
            return Err("publication adds or drops a source call occurrence");
        }
    }
    Ok(())
}

fn scalar_constant_definitions(
    function: &AbstractFunction,
) -> Option<DenseIdMap<ValueId, &Operation>> {
    let mut definitions = DenseIdMap::new();
    for operation in function.operations() {
        let value = match operation {
            Operation::IntegerConstant {
                observed: None,
                result,
                ..
            }
            | Operation::BooleanConstant { result, .. }
            | Operation::IeeeFloatConstant { result, .. } => *result,
            _ => continue,
        };
        if definitions.insert(value, operation).is_some() {
            return None;
        }
    }
    Some(definitions)
}

struct SharedBorrowEscapeFacts {
    escaping_machines: DenseIdSet<MachineId>,
    returned_borrow_escapes: DenseIdSet<MachineId>,
}

fn analyze_shared_borrow_escapes(plan: &AbstractOperationPlan) -> SharedBorrowEscapeFacts {
    let mut escaping_machines = DenseIdSet::new();
    for function in &plan.functions {
        let directly_escapes = function.operations().any(|operation| match operation {
            Operation::ObserveStorageLocation { .. }
            | Operation::UpgradeMutability { .. }
            | Operation::BoundaryCall { .. }
            | Operation::ExternalCompletion { .. } => true,
            Operation::CallStructural { callee, .. } => {
                !matches!(callee, target_vocabulary::NativeCallTarget::Machine(_))
            }
            _ => false,
        });
        if directly_escapes {
            escaping_machines.insert(function.machine);
        }
    }
    loop {
        let mut changed = false;
        for function in &plan.functions {
            if escaping_machines.contains(&function.machine) {
                continue;
            }
            let calls_escaping = function.operations().any(|operation| match operation {
                Operation::CallStructural {
                    callee: target_vocabulary::NativeCallTarget::Machine(target),
                    ..
                }
                | Operation::InvokeNoNormal { callee: target, .. } => {
                    escaping_machines.contains(target)
                }
                _ => false,
            });
            if calls_escaping {
                changed |= escaping_machines.insert(function.machine);
            }
        }
        if !changed {
            break;
        }
    }
    let mut returned_borrow_escapes = escaping_machines.clone();
    loop {
        let mut changed = false;
        for function in &plan.functions {
            if !returned_borrow_escapes.contains(&function.machine) {
                continue;
            }
            for operation in function.operations() {
                if let Operation::CallStructural {
                    callee: target_vocabulary::NativeCallTarget::Machine(target),
                    ..
                } = operation
                {
                    changed |= returned_borrow_escapes.insert(*target);
                }
            }
        }
        if !changed {
            break;
        }
    }
    SharedBorrowEscapeFacts {
        escaping_machines,
        returned_borrow_escapes,
    }
}

fn constant_scalar_array_literal(
    plan: &AbstractOperationPlan,
    function: &AbstractFunction,
    layouts: Option<&StructuralLayouts<'_>>,
    constants: Option<&DenseIdMap<ValueId, &Operation>>,
    escape_facts: &SharedBorrowEscapeFacts,
    operation: &Operation,
) -> Option<NativeByteLiteral> {
    let Operation::EstablishScalarArray {
        psi_operation,
        result,
        elements,
    } = operation
    else {
        return None;
    };
    if !result.is_unrestricted_plain() || elements.is_empty() {
        return None;
    }
    let layouts = layouts?;
    let constants = constants?;
    let storage = layouts.scalar_array_storage(result.structural_type)?;
    let shape = storage.shape();
    if !storage.matches(result.structural_type, shape, elements.len())
        || shape.byte_size == 0
        || !shape.alignment.is_power_of_two()
        || shape.alignment > 16
    {
        return None;
    }
    let alignment = u8::try_from(shape.alignment).ok()?;
    let byte_size = usize::try_from(shape.byte_size).ok()?;
    let mut bytes = vec![0u8; byte_size];
    for (ordinal, value) in elements.iter().enumerate() {
        let offset = usize::try_from(storage.element_byte_offset(ordinal)?).ok()?;
        let (width, encoded) = encode_scalar_constant(constants.get(value)?, storage.element())?;
        let end = offset.checked_add(width)?;
        if end > bytes.len() {
            return None;
        }
        bytes[offset..end].copy_from_slice(&encoded[..width]);
    }
    if !scalar_array_is_read_only(
        plan,
        function,
        *psi_operation,
        result.place,
        escape_facts,
    ) {
        return None;
    }
    Some(NativeByteLiteral {
        operation: *psi_operation,
        place: result.place,
        alignment,
        bytes: Arc::from(bytes),
    })
}

fn encode_scalar_constant(
    operation: &Operation,
    element: ClosedScalarType,
) -> Option<(usize, [u8; 16])> {
    let mut encoded = [0u8; 16];
    match (operation, element) {
        (
            Operation::IntegerConstant {
                observed: None,
                scalar_type,
                value,
                ..
            },
            ClosedScalarType::Integer(int),
        ) if *scalar_type == element.as_checking() && int.carrier() == IntegerCarrier::Fixed => {
            let bits = usize::from(int.bits());
            let width = bits.div_ceil(8);
            if !(1..=16).contains(&width) || bits != width * 8 {
                return None;
            }
            match *value {
                IntegerValue::Signed(signed) => {
                    let fits = if bits == 128 {
                        true
                    } else {
                        let min = -(1i128 << (bits - 1));
                        let max = (1i128 << (bits - 1)) - 1;
                        signed >= min && signed <= max
                    };
                    if !fits {
                        return None;
                    }
                    encoded = signed.to_le_bytes();
                }
                IntegerValue::Unsigned(unsigned) => {
                    let max = if bits == 128 {
                        u128::MAX
                    } else {
                        (1u128 << bits) - 1
                    };
                    if unsigned > max {
                        return None;
                    }
                    encoded = unsigned.to_le_bytes();
                }
            }
            Some((width, encoded))
        }
        (Operation::BooleanConstant { value, .. }, ClosedScalarType::Boolean) => {
            encoded[0] = u8::from(*value);
            Some((1, encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary32(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary32),
        ) => {
            encoded[..4].copy_from_slice(&bits.to_le_bytes());
            Some((4, encoded))
        }
        (
            Operation::IeeeFloatConstant {
                value: IeeeFloatValue::Binary64(bits),
                ..
            },
            ClosedScalarType::IeeeFloat(IeeeFloatFormat::Binary64),
        ) => {
            encoded[..8].copy_from_slice(&bits.to_le_bytes());
            Some((8, encoded))
        }
        _ => None,
    }
}

fn is_shared_borrow_type(plan: &AbstractOperationPlan, structural_type: StructuralTypeId) -> bool {
    let Some(declaration) = plan.structural_type(structural_type) else {
        return false;
    };
    matches!(
        declaration.shape,
        StructuralTypeShape::Reference {
            access: StructuralAccess::SharedBorrow,
            ..
        } | StructuralTypeShape::ElementView {
            access: Some(StructuralAccess::SharedBorrow),
            ..
        } | StructuralTypeShape::ByteSequence(
            ByteSequenceCarrier::BorrowedView {
                access: None | Some(StructuralAccess::SharedBorrow),
            }
            | ByteSequenceCarrier::BoundedView {
                access: None | Some(StructuralAccess::SharedBorrow),
                ..
            },
        )
    )
}

fn scalar_array_is_read_only(
    plan: &AbstractOperationPlan,
    function: &AbstractFunction,
    owner_operation: OperationId,
    root_place: PlaceId,
    escape_facts: &SharedBorrowEscapeFacts,
) -> bool {
    if function.arrival_parameter(root_place).is_some() {
        return false;
    }
    let mut aliases = DenseIdSet::new();
    aliases.insert(root_place);
    loop {
        let mut changed = false;
        for operation in function.operations() {
            let check_shared =
                |aliases: &DenseIdSet<PlaceId>, arg: &terminal_psi::StructuralArgument| {
                    !aliases.contains(&arg.place) || arg.access == StructuralAccess::SharedBorrow
                };
            let check_cleanup = |aliases: &DenseIdSet<PlaceId>, actions: &[CleanupAction]| {
                actions.iter().all(|action| match action {
                    CleanupAction::DiscardRoot(_) | CleanupAction::RetireHome(_) => true,
                    CleanupAction::DiscardResidual(discard) => !aliases.contains(&discard.place),
                    CleanupAction::InvokeOwned(cleanup) => {
                        !aliases.contains(&cleanup.subject.place)
                    }
                })
            };
            let mut check_binding =
                |aliases: &mut DenseIdSet<PlaceId>,
                 binding: &abstract_operations::AbstractStructuralBinding| {
                    if !aliases.contains(&binding.argument.place) {
                        return !aliases.contains(&binding.parameter);
                    }
                    if binding.argument.access != StructuralAccess::SharedBorrow {
                        return false;
                    }
                    let Some(param) = function.arrival_parameter(binding.parameter) else {
                        return false;
                    };
                    if param.access != StructuralAccess::SharedBorrow
                        || !is_shared_borrow_type(plan, param.structural_type)
                    {
                        return false;
                    }
                    changed |= aliases.insert(binding.parameter);
                    true
                };
            match operation {
                Operation::EstablishScalarArray {
                    psi_operation,
                    result,
                    ..
                } => {
                    if *psi_operation != owner_operation && aliases.contains(&result.place) {
                        return false;
                    }
                }
                Operation::PrimitiveScalarRead { .. }
                | Operation::StructuralCaseMembership { .. }
                | Operation::StructuralScalarFieldRead { .. }
                | Operation::StructuralByteSequenceFieldLength { .. }
                | Operation::StructuralByteSequenceFieldRead { .. }
                | Operation::ReleaseReference { .. }
                | Operation::EliminateEmpty { .. }
                | Operation::StructuralCase { .. } => {}
                // Exposing a storage address lets raw-memory writes mutate the
                // backing bytes, so the array must stay in writable storage.
                Operation::ObserveStorageLocation { source, .. } => {
                    if aliases.contains(source) {
                        return false;
                    }
                }
                Operation::IntegerConstant { observed, .. } => {
                    if let Some(arg) = observed
                        && !check_shared(&aliases, arg)
                    {
                        return false;
                    }
                }
                Operation::ByteSequenceRead { source, .. }
                | Operation::ByteSequenceLength { source, .. }
                | Operation::ElementViewRead { source, .. }
                | Operation::ElementViewLength { source, .. }
                | Operation::PackedIntegerUnary { source, .. }
                | Operation::PackedFloatUnary { source, .. } => {
                    if !check_shared(&aliases, source) {
                        return false;
                    }
                }
                Operation::ByteSequencePredicate { operand, .. } => {
                    if !check_shared(&aliases, operand.argument()) {
                        return false;
                    }
                }
                Operation::ByteSequenceEqual { left, right, .. } => {
                    if !check_shared(&aliases, left.argument())
                        || !check_shared(&aliases, right.argument())
                    {
                        return false;
                    }
                }
                Operation::PackedIntegerBinary { left, right, .. }
                | Operation::PackedFloatBinary { left, right, .. } => {
                    if !check_shared(&aliases, left) || !check_shared(&aliases, right) {
                        return false;
                    }
                }
                Operation::PackedIntegerTernary { a, b, c, .. }
                | Operation::PackedFloatTernary { a, b, c, .. } => {
                    if !check_shared(&aliases, a)
                        || !check_shared(&aliases, b)
                        || !check_shared(&aliases, c)
                    {
                        return false;
                    }
                }
                Operation::EstablishReference { result, source, .. }
                | Operation::ByteSequenceSubslice { result, source, .. }
                | Operation::ElementViewSubslice { result, source, .. }
                | Operation::ElementViewFixedArray { result, source, .. } => {
                    if aliases.contains(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(plan, result.structural_type)
                        {
                            return false;
                        }
                        changed |= aliases.insert(result.place);
                    } else if aliases.contains(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishElementView {
                    result,
                    destination,
                    source,
                    ..
                } => {
                    if aliases.contains(&source.place) {
                        if source.access != StructuralAccess::SharedBorrow
                            || !is_shared_borrow_type(plan, result.structural_type)
                            || (destination != &result.place && aliases.contains(destination))
                        {
                            return false;
                        }
                        changed |= aliases.insert(result.place);
                    } else if aliases.contains(&result.place) || aliases.contains(destination) {
                        return false;
                    }
                }
                Operation::StructuralLeafCopy { result, .. } => {
                    if aliases.contains(&result.place) {
                        return false;
                    }
                }
                Operation::CallStructural {
                    callee,
                    structural_arguments,
                    result,
                    ..
                } => {
                    let callee_escapes = match callee {
                        target_vocabulary::NativeCallTarget::Machine(target) => {
                            escape_facts.escaping_machines.contains(target)
                        }
                        target_vocabulary::NativeCallTarget::Callable { .. } => true,
                    };
                    if !structural_arguments.iter().all(|arg| {
                        check_shared(&aliases, arg)
                            && !(callee_escapes && aliases.contains(&arg.place))
                    }) {
                        return false;
                    }
                    if let abstract_operations::AbstractStructuralCallResult::Structural {
                        result,
                        ..
                    } = result
                        && aliases.contains(&result.place)
                    {
                        return false;
                    }
                }
                Operation::BoundaryCall {
                    structural_arguments,
                    result,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(&aliases, arg) && !aliases.contains(&arg.place))
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractBoundaryResult::Structural(result) = result
                        && aliases.contains(&result.place)
                    {
                        return false;
                    }
                }
                Operation::InvokeNoNormal {
                    callee,
                    structural_arguments,
                    ..
                } => {
                    let callee_escapes = escape_facts.escaping_machines.contains(callee);
                    if !structural_arguments.iter().all(|arg| {
                        check_shared(&aliases, arg)
                            && !(callee_escapes && aliases.contains(&arg.place))
                    }) {
                        return false;
                    }
                }
                Operation::ExternalCompletion {
                    structural_arguments,
                    ..
                } => {
                    if !structural_arguments
                        .iter()
                        .all(|arg| check_shared(&aliases, arg) && !aliases.contains(&arg.place))
                    {
                        return false;
                    }
                }
                Operation::Jump {
                    structural_bindings,
                    cleanup_actions,
                    ..
                } => {
                    if !check_cleanup(&aliases, cleanup_actions) {
                        return false;
                    }
                    for binding in structural_bindings {
                        if !check_binding(&mut aliases, binding) {
                            return false;
                        }
                    }
                }
                Operation::Conditional {
                    when_true,
                    when_false,
                    ..
                } => {
                    for successor in [when_true, when_false] {
                        if !check_cleanup(&aliases, &successor.cleanup_actions) {
                            return false;
                        }
                        for binding in &successor.structural_bindings {
                            if !check_binding(&mut aliases, binding) {
                                return false;
                            }
                        }
                    }
                }
                Operation::Return {
                    cleanup_actions, ..
                }
                | Operation::ReturnUnit {
                    cleanup_actions, ..
                } => {
                    if !check_cleanup(&aliases, cleanup_actions) {
                        return false;
                    }
                }
                Operation::ReturnStructural {
                    source,
                    trivial_affine_locals,
                    cleanup_actions,
                    ..
                } => {
                    let returns_shared_borrow = function
                        .result
                        .structural()
                        .is_some_and(|res| is_shared_borrow_type(plan, res.structural_type));
                    if (aliases.contains(source)
                        && returns_shared_borrow
                        && escape_facts
                            .returned_borrow_escapes
                            .contains(&function.machine))
                        || trivial_affine_locals
                            .iter()
                            .any(|(_, place, _)| aliases.contains(&place.id))
                        || !check_cleanup(&aliases, cleanup_actions)
                    {
                        return false;
                    }
                }
                Operation::EstablishActivationClaim { result, .. }
                | Operation::EstablishNativeCodeLayout { result, .. }
                | Operation::EstablishPrimitiveLocal { result, .. }
                | Operation::EstablishZeroedStructural { result, .. }
                | Operation::EstablishStructuralLocal { result, .. } => {
                    if aliases.contains(&result.place) {
                        return false;
                    }
                }
                Operation::EstablishStructuralArray {
                    result, elements, ..
                } => {
                    if aliases.contains(&result.place)
                        || elements.iter().any(|arg| aliases.contains(&arg.place))
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceConcatenation {
                    result,
                    left,
                    right,
                    ..
                } => {
                    if aliases.contains(&result.place)
                        || aliases.contains(&left.source())
                        || aliases.contains(&right.source())
                    {
                        return false;
                    }
                }
                Operation::EstablishByteSequenceLiteral { place, .. }
                | Operation::EstablishTrivialAffineLocal { place, .. } => {
                    if aliases.contains(&place.id) {
                        return false;
                    }
                }
                Operation::EstablishRecord { result, fields, .. }
                | Operation::EstablishCase { result, fields, .. } => {
                    if aliases.contains(&result.place)
                        || fields.iter().any(|field| match &field.value {
                            terminal_psi::RecordFieldValue::Structural(arg) => {
                                aliases.contains(&arg.place)
                            }
                            terminal_psi::RecordFieldValue::Uninitialized
                            | terminal_psi::RecordFieldValue::Scalar { .. }
                            | terminal_psi::RecordFieldValue::PendingScalar { .. } => false,
                        })
                    {
                        return false;
                    }
                }
                Operation::ReleaseActivationClaim { source, .. }
                | Operation::GlobalDescriptorTable { source, .. }
                | Operation::FxState { source, .. }
                | Operation::PrivilegeExit {
                    restored_registers: Some(source),
                    ..
                }
                | Operation::ByteSequenceWrite {
                    destination: source,
                    ..
                }
                | Operation::ElementViewWrite {
                    destination: source,
                    ..
                }
                | Operation::DecomposeStructuralValue {
                    subject: source, ..
                } => {
                    if aliases.contains(&source.place) {
                        return false;
                    }
                }
                Operation::SplitActivationClaim { result, source, .. }
                | Operation::MoveStructuralValue { result, source, .. }
                | Operation::EstablishAccessReference { result, source, .. }
                | Operation::UpgradeMutability { result, source, .. } => {
                    if aliases.contains(&result.place) || aliases.contains(&source.place) {
                        return false;
                    }
                }
                Operation::MergeActivationClaim {
                    result,
                    lower,
                    upper,
                    ..
                } => {
                    if aliases.contains(&result.place)
                        || aliases.contains(&lower.place)
                        || aliases.contains(&upper.place)
                    {
                        return false;
                    }
                }
                Operation::BorrowAt { result, .. } => {
                    if aliases.contains(&result.place) {
                        return false;
                    }
                }
                Operation::ActivateTaskRegister {
                    gdt,
                    task_state,
                    scratch,
                    ..
                } => {
                    if aliases.contains(&gdt.place)
                        || aliases.contains(&task_state.place)
                        || aliases.contains(&scratch.place)
                    {
                        return false;
                    }
                }
                Operation::ReloadSegmentDescriptors { gdt, scratch, .. } => {
                    if aliases.contains(&gdt.place) || aliases.contains(&scratch.place) {
                        return false;
                    }
                }
                Operation::PrimitiveLocalStore { destination, .. }
                | Operation::StructuralByteSequenceFieldByteStore { destination, .. } => {
                    if aliases.contains(destination) {
                        return false;
                    }
                }
                Operation::ByteSequenceStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteSequenceFieldStore {
                    destination,
                    source,
                    ..
                }
                | Operation::StructuralByteViewFieldStore {
                    destination,
                    source,
                    ..
                } => {
                    if aliases.contains(destination) || aliases.contains(source) {
                        return false;
                    }
                }
                Operation::WriteOnlyPrimitiveStore { destination, .. }
                | Operation::StructuralScalarFieldStore { destination, .. } => {
                    if aliases.contains(&destination.place()) {
                        return false;
                    }
                }
                Operation::MoveStructuralField { result, source, .. } => {
                    if aliases.contains(&result.place) || aliases.contains(&source.place()) {
                        return false;
                    }
                }
                Operation::StoreStructuralField {
                    destination, value, ..
                } => {
                    if aliases.contains(&destination.place()) || aliases.contains(&value.place) {
                        return false;
                    }
                }
                Operation::TransformContent {
                    result,
                    source,
                    parents,
                    ..
                } => {
                    if aliases.contains(&result.place)
                        || aliases.contains(&source.place)
                        || parents.iter().any(|parent| aliases.contains(&parent.place))
                    {
                        return false;
                    }
                }
                Operation::AtomicEvent { event, .. } => {
                    if let Some(place) = event.place()
                        && aliases.contains(&place)
                    {
                        return false;
                    }
                    if let abstract_operations::AbstractAtomicEvent::CompareExchangeOnce {
                        outcome,
                        ..
                    } = event
                        && aliases.contains(&outcome.place)
                    {
                        return false;
                    }
                }
                Operation::MachineAddress { .. }
                | Operation::ReadSegmentSelector { .. }
                | Operation::ReadTaskRegister { .. }
                | Operation::SelectMachine { .. }
                | Operation::PortWrite { .. }
                | Operation::RegisterAccess { .. }
                | Operation::Call { .. }
                | Operation::IeeeFloatConstant { .. }
                | Operation::FloatResultPolicy { .. }
                | Operation::NearestIeeeFloatFusedMultiplyAdd { .. }
                | Operation::IeeeFloatCompare { .. }
                | Operation::BooleanConstant { .. }
                | Operation::BooleanNot { .. }
                | Operation::BooleanEqual { .. }
                | Operation::IntegerEqual { .. }
                | Operation::IntegerLessThan { .. }
                | Operation::IntegerLessOrEqual { .. }
                | Operation::IntegerBitwiseNot { .. }
                | Operation::IntegerBitOp { .. }
                | Operation::IntegerWiden { .. }
                | Operation::IntegerExactCast { .. }
                | Operation::ScalarRepresentationView { .. }
                | Operation::IntegerBitwiseAnd { .. }
                | Operation::IntegerBitwiseOr { .. }
                | Operation::IntegerBitwiseXor { .. }
                | Operation::IntegerShift { .. }
                | Operation::IntegerArithmetic { .. }
                | Operation::TrappingInteger { .. }
                | Operation::Crash { .. }
                | Operation::PrivilegeExit {
                    restored_registers: None,
                    ..
                } => {}
            }
        }
        if !changed {
            return true;
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use abstract_operations::{AbstractBlock, AbstractFunction, AbstractFunctionResult};
    use semantic_vocabulary::{BlockId, EdgeId, MachineId, OperationId, ValueId};

    fn source() -> AbstractOperationPlan {
        let machine = MachineId::new(1).unwrap();
        AbstractOperationPlan {
            psi: terminal_psi::TerminalPsiIdentity {
                vocabulary_marker: terminal_psi::VocabularyMarker::CURRENT,
                program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([1; 32]),
            },
            entry: machine,
            structural_types: Vec::new().into(),
            boundary_machines: Vec::new(),
            provider_candidates: Vec::new(),
            callables: Default::default(),
            identities: terminal_psi::TerminalIdentityTableBuilder::default().build(),
            functions: vec![AbstractFunction {
                machine,
                attachment: None,
                entry: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                result: AbstractFunctionResult::Unit,
                entry_claims: Vec::new(),
                block_entry_claims: Vec::new(),
                published_service_ceiling: Vec::new(),
                blocks: vec![AbstractBlock {
                    block: BlockId::new(1).unwrap(),
                    parameters: Vec::new(),
                    structural_parameters: Vec::new(),
                    operations: vec![
                        Operation::BooleanConstant {
                            psi_operation: OperationId::new(1).unwrap(),
                            result: ValueId::new(1).unwrap(),
                            value: true,
                        },
                        Operation::ReturnUnit {
                            psi_edge: EdgeId::new(1).unwrap(),
                            cleanup_actions: Vec::new(),
                        },
                    ],
                }],
            }],
        }
    }

    #[test]
    fn a_resealed_call_at_a_noncall_operation_is_not_a_source_invocation() {
        let source = source();
        let original = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &original).unwrap();
        let mut functions = original.functions().to_vec();
        functions[0].call_targets.push((
            OperationId::new(1).unwrap(),
            target_vocabulary::NativeCallTarget::Machine(source.entry),
        ));
        let forged =
            NativePublicationFacts::seal(functions, original.code_catalogs().clone()).unwrap();
        assert_ne!(forged.identity_bytes(), original.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &forged),
            Err("publication adds or drops a source call occurrence")
        );
    }

    #[test]
    fn resealed_callable_catalogs_still_need_original_correspondence() {
        let mut source = source();
        source
            .callables
            .machine_envelopes
            .push(Some(terminal_psi::TerminalMachineEnvelope {
                machine: source.entry,
                envelope: terminal_psi::TerminalCallableEnvelope {
                    service_reach: Vec::new(),
                    invocations: Vec::new(),
                    suspends: false,
                    blocks: false,
                    termination: terminal_psi::TerminalCallableTermination::NotGuaranteed,
                },
            }));
        let original = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &original).unwrap();
        let mut changed_catalog = source.callables.clone();
        changed_catalog.machine_envelopes[0]
            .as_mut()
            .unwrap()
            .envelope
            .blocks = true;
        let changed = NativePublicationFacts::seal(
            original.functions().to_vec(),
            target_vocabulary::NativeCodeCatalogs::seal(changed_catalog).unwrap(),
        )
        .unwrap();
        assert_ne!(original.identity_bytes(), changed.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication code catalogs differ from their source")
        );
        let missing =
            NativePublicationFacts::seal(original.functions().to_vec(), Default::default())
                .unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication code catalogs differ from their source")
        );
    }

    #[test]
    fn resealed_source_ordinals_still_need_exact_original_correspondence() {
        let source = source();
        let facts = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &facts).unwrap();
        let mut changed = facts.functions().to_vec();
        changed[0].sites[1].1 = 0;
        let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
        assert_ne!(facts.identity_bytes(), changed.identity_bytes());
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication edge site differs from its source ordinal")
        );
        let mut missing = facts.functions().to_vec();
        missing[0].sites.pop();
        let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication edge site differs from its source ordinal")
        );
        let mut extra = facts.functions().to_vec();
        extra[0].sites.insert(
            1,
            (PsiProvenance::Operation(OperationId::new(2).unwrap()), 1),
        );
        let extra = NativePublicationFacts::seal(extra, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &extra),
            Err("publication adds or drops a source site or literal")
        );
    }

    #[test]
    fn resealed_quoted_bytes_and_missing_literals_still_need_the_original_source() {
        let mut source = source();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let structural_type = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let view = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: structural_type,
            identity: names.intern("quoted bytes"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: terminal_psi::StructuralTypeShape::ByteSequence(
                terminal_psi::ByteSequenceCarrier::BorrowedView { access: None },
            ),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        source.identities = names.build();
        source.structural_types = vec![view.clone()].into();
        let operation = OperationId::new(2).unwrap();
        source.functions[0].blocks[0].operations.insert(
            1,
            Operation::EstablishByteSequenceLiteral {
                psi_operation: operation,
                place: terminal_psi::StructuralPlaceDeclaration {
                    id: semantic_vocabulary::PlaceId::new(1).unwrap(),
                    kind: semantic_vocabulary::StructuralPlaceKind::ByteSequenceLiteral {
                        declaration_ordinal: 0,
                        structural_type,
                    },
                },
                structural_type: view,
                bytes: b"quoted\0octets".to_vec(),
                qualifications: Vec::new(),
            },
        );
        let facts = capture_source_publication(&source).unwrap();
        verify_source_publication(&source, &facts).unwrap();
        assert_eq!(
            facts.functions()[0]
                .byte_literal(operation)
                .unwrap()
                .bytes
                .as_ref(),
            b"quoted\0octets"
        );
        let mut changed = facts.functions().to_vec();
        changed[0].byte_literals[0].bytes = Arc::from(b"other".as_slice());
        let changed = NativePublicationFacts::seal(changed, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &changed),
            Err("publication literal differs from its source place or bytes")
        );
        let mut missing = facts.functions().to_vec();
        missing[0].byte_literals.clear();
        let missing = NativePublicationFacts::seal(missing, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&source, &missing),
            Err("publication literal is missing from its source occurrence")
        );
    }

    fn scalar_array_plan(mutable: bool) -> (AbstractOperationPlan, OperationId) {
        let mut source = source();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let u32_ty = semantic_vocabulary::StructuralTypeId::new(1).unwrap();
        let array_ty = semantic_vocabulary::StructuralTypeId::new(2).unwrap();
        let ref_ty = semantic_vocabulary::StructuralTypeId::new(3).unwrap();
        let scalar_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: u32_ty,
            identity: names.intern("u32"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::PrimitiveScalar(semantic_vocabulary::ScalarType::Integer(
                semantic_vocabulary::IntegerType::new(
                    semantic_vocabulary::IntegerSign::Unsigned,
                    32,
                )
                .unwrap(),
            )),
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let array_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: array_ty,
            identity: names.intern("[u32; 2]"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::FixedArray {
                element: u32_ty,
                length: terminal_psi::ArrayExtent::Literal(2),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        let access = if mutable {
            StructuralAccess::MutableBorrow
        } else {
            StructuralAccess::SharedBorrow
        };
        let ref_decl = terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: ref_ty,
            identity: names.intern("@[u32; 2]"),
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::Reference {
                referent: array_ty,
                access,
            },
            scalar_restriction: None,
            requires: Vec::new(),
        };
        source.identities = names.build();
        source.structural_types = vec![scalar_decl, array_decl, ref_decl].into();
        let u32_scalar = semantic_vocabulary::ScalarType::Integer(
            semantic_vocabulary::IntegerType::new(semantic_vocabulary::IntegerSign::Unsigned, 32)
                .unwrap(),
        );
        let v0 = ValueId::new(2).unwrap();
        let v1 = ValueId::new(3).unwrap();
        let arr_place = PlaceId::new(1).unwrap();
        let ref_place = PlaceId::new(2).unwrap();
        let arr_op = OperationId::new(4).unwrap();
        source.functions[0].blocks[0].operations = vec![
            Operation::IntegerConstant {
                psi_operation: OperationId::new(2).unwrap(),
                observed: None,
                result: v0,
                scalar_type: u32_scalar,
                value: IntegerValue::Unsigned(0x1122_3344),
            },
            Operation::IntegerConstant {
                psi_operation: OperationId::new(3).unwrap(),
                observed: None,
                result: v1,
                scalar_type: u32_scalar,
                value: IntegerValue::Unsigned(0x5566_7788),
            },
            Operation::EstablishScalarArray {
                psi_operation: arr_op,
                result: terminal_psi::StructuralOperationResult {
                    place: arr_place,
                    structural_type: array_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                elements: vec![v0, v1],
            },
            Operation::EstablishReference {
                psi_operation: OperationId::new(5).unwrap(),
                result: terminal_psi::StructuralOperationResult {
                    place: ref_place,
                    structural_type: ref_ty,
                    multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                    qualifications: Vec::new(),
                    projected_qualifications: Vec::new(),
                    additional_input_qualifications: Vec::new(),
                    qualification_establishments: Vec::new(),
                    claims: Vec::new(),
                },
                source: terminal_psi::StructuralArgument::whole(arr_place, access),
                storage: None,
            },
            Operation::ReturnUnit {
                psi_edge: EdgeId::new(1).unwrap(),
                cleanup_actions: Vec::new(),
            },
        ];
        (source, arr_op)
    }

    #[test]
    fn read_only_constant_scalar_array_joins_publication_with_alignment_and_rejects_tampering() {
        let (plan, operation) = scalar_array_plan(false);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        let literal = facts.functions()[0].byte_literal(operation).unwrap();
        assert_eq!(literal.alignment, 4);
        assert_eq!(
            literal.bytes.as_ref(),
            [0x44, 0x33, 0x22, 0x11, 0x88, 0x77, 0x66, 0x55]
        );
        let mut wrong_align = facts.functions().to_vec();
        wrong_align[0].byte_literals[0].alignment = 1;
        let wrong_align =
            NativePublicationFacts::seal(wrong_align, facts.code_catalogs().clone()).unwrap();
        assert_eq!(
            verify_source_publication(&plan, &wrong_align),
            Err("publication literal differs from its source place or bytes")
        );
    }

    #[test]
    fn mutably_borrowed_constant_scalar_array_stays_off_literal_pool() {
        let (plan, operation) = scalar_array_plan(true);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn address_observed_constant_scalar_array_stays_off_literal_pool() {
        let (mut plan, operation) = scalar_array_plan(false);
        let ref_place = PlaceId::new(2).unwrap();
        let address_op = Operation::ObserveStorageLocation {
            query: terminal_psi::StorageLocationQuery::Address,
            psi_operation: OperationId::new(6).unwrap(),
            result: abstract_operations::AbstractResult {
                value: ValueId::new(4).unwrap(),
                scalar_type: semantic_vocabulary::ScalarType::Integer(
                    semantic_vocabulary::IntegerType::new(
                        semantic_vocabulary::IntegerSign::Unsigned,
                        64,
                    )
                    .unwrap(),
                ),
            },
            source: ref_place,
            path: Vec::new(),
        };
        let ops = &mut plan.functions[0].blocks[0].operations;
        let ret = ops.pop().unwrap();
        ops.push(address_op);
        ops.push(ret);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn element_view_passed_to_non_escaping_callee_joins_literal_pool_despite_unrelated_escape() {
        let (mut plan, operation) = scalar_array_plan(false);
        let arr_place = PlaceId::new(1).unwrap();
        let view_place = PlaceId::new(3).unwrap();
        let u32_ty = StructuralTypeId::new(1).unwrap();
        let view_ty = StructuralTypeId::new(4).unwrap();
        let mut names = terminal_psi::TerminalIdentityTableBuilder::default();
        let view_ident = names.intern("@[u32]");
        let mut types = plan.structural_types.as_slice().to_vec();
        types.push(terminal_psi::StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            quotient_carrier: None,
            id: view_ty,
            identity: view_ident,
            owns_linear_claim: false,
            multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
            no_code_affine_cleanup: true,
            descriptor_cleanup: false,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            shape: StructuralTypeShape::ElementView {
                element: u32_ty,
                access: Some(StructuralAccess::SharedBorrow),
            },
            scalar_restriction: None,
            requires: Vec::new(),
        });
        plan.structural_types = types.into();
        let helper = MachineId::new(2).unwrap();
        let unrelated = MachineId::new(3).unwrap();
        plan.functions.push(AbstractFunction {
            machine: helper,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![AbstractBlock {
                block: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![Operation::ReturnUnit {
                    psi_edge: EdgeId::new(1).unwrap(),
                    cleanup_actions: Vec::new(),
                }],
            }],
        });
        plan.functions.push(AbstractFunction {
            machine: unrelated,
            attachment: None,
            entry: BlockId::new(1).unwrap(),
            parameters: Vec::new(),
            structural_parameters: Vec::new(),
            result: AbstractFunctionResult::Unit,
            entry_claims: Vec::new(),
            block_entry_claims: Vec::new(),
            published_service_ceiling: Vec::new(),
            blocks: vec![AbstractBlock {
                block: BlockId::new(1).unwrap(),
                parameters: Vec::new(),
                structural_parameters: Vec::new(),
                operations: vec![
                    Operation::ObserveStorageLocation {
                        query: terminal_psi::StorageLocationQuery::Address,
                        psi_operation: OperationId::new(1).unwrap(),
                        result: abstract_operations::AbstractResult {
                            value: ValueId::new(1).unwrap(),
                            scalar_type: semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    64,
                                )
                                .unwrap(),
                            ),
                        },
                        source: PlaceId::new(1).unwrap(),
                        path: Vec::new(),
                    },
                    Operation::ReturnUnit {
                        psi_edge: EdgeId::new(1).unwrap(),
                        cleanup_actions: Vec::new(),
                    },
                ],
            }],
        });
        let ops = &mut plan.functions[0].blocks[0].operations;
        let ret = ops.pop().unwrap();
        ops.push(Operation::EstablishElementView {
            psi_operation: OperationId::new(6).unwrap(),
            result: terminal_psi::StructuralOperationResult {
                place: view_place,
                structural_type: view_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                additional_input_qualifications: Vec::new(),
                qualification_establishments: Vec::new(),
                claims: Vec::new(),
            },
            destination: view_place,
            source: terminal_psi::StructuralArgument::whole(
                arr_place,
                StructuralAccess::SharedBorrow,
            ),
            element: u32_ty,
            region: terminal_psi::ElementViewRegion::WholeCollection,
        });
        ops.push(Operation::CallStructural {
            psi_operation: OperationId::new(7).unwrap(),
            suspension_crossing: None,
            callee: target_vocabulary::NativeCallTarget::Machine(helper),
            opening: None,
            arguments: Vec::new(),
            structural_arguments: vec![terminal_psi::StructuralArgument::whole(
                view_place,
                StructuralAccess::SharedBorrow,
            )],
            claim_transfers: Vec::new(),
            result: abstract_operations::AbstractStructuralCallResult::Unit,
            requirement_obligations: Vec::new(),
            crash_continuations: Vec::new(),
        });
        ops.push(ret);
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_some());

        // Passing the same view to an escaping callee must stay off the literal pool.
        let call_idx = plan.functions[0].blocks[0].operations.len() - 2;
        if let Operation::CallStructural { callee, .. } =
            &mut plan.functions[0].blocks[0].operations[call_idx]
        {
            *callee = target_vocabulary::NativeCallTarget::Machine(unrelated);
        }
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_none());
    }

    #[test]
    fn constant_scalar_array_returned_by_value_joins_literal_pool() {
        let (mut plan, operation) = scalar_array_plan(false);
        let arr_place = PlaceId::new(1).unwrap();
        let array_ty = StructuralTypeId::new(2).unwrap();
        plan.functions[0].result =
            AbstractFunctionResult::Structural(terminal_psi::StructuralResultDeclaration {
                place: PlaceId::new(9).unwrap(),
                structural_type: array_ty,
                multiplicity: terminal_psi::StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
                reference_sources: Vec::new(),
            });
        let ops = &mut plan.functions[0].blocks[0].operations;
        ops.pop();
        ops.push(Operation::ReturnStructural {
            psi_edge: EdgeId::new(1).unwrap(),
            source: arr_place,
            returned_claims: Vec::new(),
            trivial_affine_locals: Vec::new(),
            cleanup_actions: Vec::new(),
        });
        let facts = capture_source_publication(&plan).unwrap();
        verify_source_publication(&plan, &facts).unwrap();
        assert!(facts.functions()[0].byte_literal(operation).is_some());
    }
}

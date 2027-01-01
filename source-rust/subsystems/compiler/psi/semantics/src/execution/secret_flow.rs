// Enforces first-class scalar secrecy flow across lowered Terminal Psi machines
// (`wiki/spec/language/secret_data.md`, #30771):
// - Stable classification across locals, fields, aliases, joins, loop edges,
//   stored versions, raw views, recasts, and call inputs/results/writes.
// - Public lengths and indexing into secret arrays/slices with public indices.
// - Refusal of secret-dependent control, addresses, indices, shift counts,
//   division/remainder, traps, raw byte views, secret-stripping casts, and
//   mutable public-to-secret reclassifications.
// - Explicit `ScalarClassify`, `ScalarSelect`, `ScalarDeclassify`, and
//   `ReclassifyStorage` contracts (releasing a copy never alters its source).

use crate::descriptors::descriptor_lifetimes::StructuralTypeIndex;
use crate::execution::static_reach;
use crate::scalars::scalar_qualifications::{field_secrecy, primitive_secrecy};
use semantic_vocabulary::{
    BlockId, IntegerCarrier, MachineId, OperationId, PlaceId, ScalarSecrecy, ScalarType,
    StructuralFieldId, StructuralTypeId, ValueId,
};
use std::collections::HashMap;
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
    ValueDeclaration,
};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SecretFlowSite {
    Module,
    Operation(OperationId),
    Block(BlockId),
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct SecretFlowViolation {
    pub machine: Option<MachineId>,
    pub site: SecretFlowSite,
    pub detail: &'static str,
}

type SecretFlowResult = Result<(), SecretFlowViolation>;

/// Plain fixed-width signed/unsigned integers and Booleans (sized or unsized)
/// are the only scalar carriers admitted under `Classified` / `Secret`.
pub fn is_admitted_secret_scalar(scalar_type: ScalarType) -> bool {
    match scalar_type {
        ScalarType::Integer(integer_type) => integer_type.carrier() == IntegerCarrier::Fixed,
        ScalarType::BooleanBits(_) | ScalarType::UnsizedBoolean => true,
        ScalarType::IeeeFloat(_) | ScalarType::Callable(_) => false,
    }
}

/// Returns true if `type_id` contains any classified secret scalar leaf.
pub fn type_contains_secret_in_module(module: &TerminalModule, type_id: StructuralTypeId) -> bool {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut secret_cache: HashMap<StructuralTypeId, bool> = HashMap::new();
    contains_secret(module, &types, &mut secret_cache, type_id)
}

/// Returns true if `machine` mentions any secret scalar, secret storage type,
/// or secret-specific operation (`ScalarSelect`, `ScalarClassify`,
/// `ScalarDeclassify`, `ReclassifyStorage`).
pub fn machine_contains_secret(module: &TerminalModule, machine: &TerminalMachine) -> bool {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut secret_cache: HashMap<StructuralTypeId, bool> = HashMap::new();
    machine_contains_secret_in(module, &types, &mut secret_cache, machine)
}

fn machine_contains_secret_in(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    secret_cache: &mut HashMap<StructuralTypeId, bool>,
    machine: &TerminalMachine,
) -> bool {
    if machine
        .contract
        .parameters
        .iter()
        .any(|param| param.secrecy.is_secret())
        || machine
            .contract
            .result
            .scalar_ref()
            .is_some_and(|result| result.secrecy.is_secret())
        || machine
            .contract
            .structural_parameters
            .iter()
            .any(|param| contains_secret(module, types, secret_cache, param.structural_type))
        || matches!(
            &machine.contract.result,
            TerminalMachineResult::Structural(result)
                if contains_secret(module, types, secret_cache, result.structural_type)
        )
    {
        return true;
    }
    for place in &machine.structural_places {
        if let semantic_vocabulary::StructuralPlaceKind::OperationResult {
            structural_type, ..
        } = place.kind
            && contains_secret(module, types, secret_cache, structural_type)
        {
            return true;
        }
    }
    for block in &machine.blocks {
        if block
            .parameters
            .iter()
            .any(|param| param.secrecy.is_secret())
            || block
                .structural_parameters
                .iter()
                .any(|param| contains_secret(module, types, secret_cache, param.structural_type))
        {
            return true;
        }
        for op in &block.operations {
            if op
                .result
                .scalar()
                .is_some_and(|result| result.secrecy.is_secret())
                || op.result.structural().is_some_and(|result| {
                    contains_secret(module, types, secret_cache, result.structural_type)
                })
                || matches!(
                    op.kind,
                    OperationKind::ScalarSelect { .. }
                        | OperationKind::ScalarClassify { .. }
                        | OperationKind::ScalarDeclassify { .. }
                        | OperationKind::ReclassifyStorage { .. }
                )
            {
                return true;
            }
            if let OperationKind::BoundaryCall { boundary, .. } = op.kind
                && let Some(decl) = module.boundary_machine(boundary)
                && boundary_contains_secret(module, types, secret_cache, decl)
            {
                return true;
            }
        }
    }
    false
}

fn boundary_contains_secret(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    secret_cache: &mut HashMap<StructuralTypeId, bool>,
    decl: &terminal_psi::BoundaryMachineDeclaration,
) -> bool {
    !decl.scalar_secret_parameters.is_empty()
        || decl
            .structural_parameters
            .iter()
            .any(|param| contains_secret(module, types, secret_cache, param.structural_type))
        || match &decl.result {
            terminal_psi::BoundaryMachineResult::Unit => false,
            terminal_psi::BoundaryMachineResult::Scalar(result) => result.secrecy.is_secret(),
            terminal_psi::BoundaryMachineResult::Structural(result) => {
                contains_secret(module, types, secret_cache, result.structural_type)
            }
        }
}

/// Returns true if any declaration, boundary, or machine in `module` carries
/// secret data or secret operations.
pub fn module_contains_secret(module: &TerminalModule) -> bool {
    if module
        .types
        .scalar_qualifications
        .fields
        .iter()
        .any(|row| row.value_type.secrecy.is_secret())
        || module
            .types
            .scalar_qualifications
            .primitives
            .iter()
            .any(|row| row.value_type.secrecy.is_secret())
    {
        return true;
    }
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut secret_cache: HashMap<StructuralTypeId, bool> = HashMap::new();
    if module
        .interfaces
        .boundary_machines
        .iter()
        .any(|decl| boundary_contains_secret(module, &types, &mut secret_cache, decl))
    {
        return true;
    }
    module
        .machines
        .iter()
        .any(|machine| machine_contains_secret_in(module, &types, &mut secret_cache, machine))
}

pub fn validate_module(module: &TerminalModule) -> SecretFlowResult {
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut secret_type_cache: HashMap<StructuralTypeId, bool> = HashMap::new();
    for machine in &module.machines {
        validate_machine(module, &types, &mut secret_type_cache, machine)?;
    }
    Ok(())
}

/// Full portable-Psi admission check for classified scalars, storage, calls,
/// boundaries, and transitive Core `Declassification` service reach.
pub fn validate_module_admission(module: &TerminalModule) -> SecretFlowResult {
    let violate_module = |detail: &'static str| SecretFlowViolation {
        machine: None,
        site: SecretFlowSite::Module,
        detail,
    };

    for row in &module.types.scalar_qualifications.fields {
        if row.value_type.secrecy.is_secret()
            && (!is_admitted_secret_scalar(row.value_type.scalar_type)
                || row.value_type.scalar_type == ScalarType::UnsizedBoolean)
        {
            return Err(violate_module(
                "stored scalar field secrecy requires a fixed-width integer or sized Boolean carrier",
            ));
        }
    }
    for row in &module.types.scalar_qualifications.primitives {
        if row.value_type.secrecy.is_secret()
            && (!is_admitted_secret_scalar(row.value_type.scalar_type)
                || row.value_type.scalar_type == ScalarType::UnsizedBoolean)
        {
            return Err(violate_module(
                "stored primitive scalar secrecy requires a fixed-width integer or sized Boolean carrier",
            ));
        }
    }
    for decl in &module.interfaces.boundary_machines {
        if !decl
            .scalar_secret_parameters
            .windows(2)
            .all(|pair| pair[0] < pair[1])
        {
            return Err(violate_module(
                "boundary secret scalar parameter indices must be strictly increasing",
            ));
        }
        for &index in &decl.scalar_secret_parameters {
            let Some(&scalar_type) = decl.scalar_parameters.get(index as usize) else {
                return Err(violate_module(
                    "boundary secret scalar parameter index exceeds declared scalar parameters",
                ));
            };
            if !is_admitted_secret_scalar(scalar_type) {
                return Err(violate_module(
                    "boundary secret scalar parameter requires a fixed-width integer or Boolean carrier",
                ));
            }
        }
        if let terminal_psi::BoundaryMachineResult::Scalar(result) = &decl.result
            && result.secrecy.is_secret()
            && !is_admitted_secret_scalar(result.scalar_type)
        {
            return Err(violate_module(
                "boundary secret scalar result requires a fixed-width integer or Boolean carrier",
            ));
        }
    }

    for machine in &module.machines {
        let violate_machine = |detail: &'static str| SecretFlowViolation {
            machine: Some(machine.id),
            site: SecretFlowSite::Block(machine.entry),
            detail,
        };
        for param in &machine.contract.parameters {
            if param.secrecy.is_secret() && !is_admitted_secret_scalar(param.scalar_type) {
                return Err(violate_machine(
                    "secret machine parameter requires a fixed-width integer or Boolean carrier",
                ));
            }
        }
        if let TerminalMachineResult::Scalar(result) = machine.contract.result
            && result.secrecy.is_secret()
            && !is_admitted_secret_scalar(result.scalar_type)
        {
            return Err(violate_machine(
                "secret machine result requires a fixed-width integer or Boolean carrier",
            ));
        }
        for block in &machine.blocks {
            for param in &block.parameters {
                if param.secrecy.is_secret() && !is_admitted_secret_scalar(param.scalar_type) {
                    return Err(SecretFlowViolation {
                        machine: Some(machine.id),
                        site: SecretFlowSite::Block(block.id),
                        detail: "secret block parameter requires a fixed-width integer or Boolean carrier",
                    });
                }
            }
            for op in &block.operations {
                if let Some(result) = op.result.scalar()
                    && result.secrecy.is_secret()
                    && !is_admitted_secret_scalar(result.scalar_type)
                {
                    return Err(SecretFlowViolation {
                        machine: Some(machine.id),
                        site: SecretFlowSite::Operation(op.id),
                        detail: "secret operation result requires a fixed-width integer or Boolean carrier",
                    });
                }
            }
        }
    }

    validate_module(module)?;

    // Verify transitive Core `Declassification` service reach cannot be stripped
    // from machine ceilings, declared reach, or root reach in saved Psi.
    if let Ok(declass_decl) = module.core_declassification_service() {
        let declassification_service = declass_decl.id;
        let mut reaches_declassification: HashMap<MachineId, bool> =
            HashMap::with_capacity(module.machines.len());
        for machine in &module.machines {
            let direct = machine.operations().any(|op| {
                if matches!(op.kind, OperationKind::ScalarDeclassify { .. }) {
                    true
                } else if let OperationKind::BoundaryCall { boundary, .. } = op.kind {
                    module.boundary_machine(boundary).is_some_and(|decl| {
                        decl.fixed_service_reach.contains(&declassification_service)
                            || decl
                                .published_service_ceiling
                                .contains(&declassification_service)
                    })
                } else {
                    false
                }
            }) || static_reach::direct_machine_service_reach(module, machine)
                .is_ok_and(|reach| reach.contains(&declassification_service));
            reaches_declassification.insert(machine.id, direct);
        }
        loop {
            let mut changed = false;
            for machine in &module.machines {
                if *reaches_declassification.get(&machine.id).unwrap_or(&false) {
                    continue;
                }
                let transitive = machine.module_invocations().any(|call| {
                    reaches_declassification
                        .get(&call.inputs.callee)
                        .copied()
                        .unwrap_or(false)
                });
                if transitive {
                    reaches_declassification.insert(machine.id, true);
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }

        for machine in &module.machines {
            if !reaches_declassification
                .get(&machine.id)
                .copied()
                .unwrap_or(false)
            {
                continue;
            }
            if let Some(declared) = &machine.contract.declared_service_reach
                && !declared.contains(&declassification_service)
            {
                return Err(SecretFlowViolation {
                    machine: Some(machine.id),
                    site: SecretFlowSite::Block(machine.entry),
                    detail: "machine reaches Core Declassification outside its declared service reach",
                });
            }
            if !machine
                .contract
                .published_service_ceiling
                .contains(&declassification_service)
            {
                return Err(SecretFlowViolation {
                    machine: Some(machine.id),
                    site: SecretFlowSite::Block(machine.entry),
                    detail: "machine reaching Core Declassification must publish Declassification in its service ceiling",
                });
            }
        }

        if let Some(terminal_psi::TargetMachineCallable::Machine(entry_id)) = module.entry
            && reaches_declassification
                .get(&entry_id)
                .copied()
                .unwrap_or(false)
            && !module
                .interfaces
                .root_service_reach
                .concrete
                .contains(&declassification_service)
        {
            return Err(SecretFlowViolation {
                machine: Some(entry_id),
                site: SecretFlowSite::Module,
                detail: "entry reaching Core Declassification must publish Declassification in root service reach",
            });
        }
    }

    Ok(())
}

fn type_contains_secret(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    cache: &mut HashMap<StructuralTypeId, bool>,
    visiting: &mut Vec<StructuralTypeId>,
    type_id: StructuralTypeId,
) -> bool {
    if let Some(&cached) = cache.get(&type_id) {
        return cached;
    }
    if visiting.contains(&type_id) {
        return false;
    }
    visiting.push(type_id);
    let result = if let Some(decl) = types.find(type_id) {
        match &decl.shape {
            StructuralTypeShape::PrimitiveScalar(_) => {
                primitive_secrecy(module, type_id).is_secret()
            }
            StructuralTypeShape::Reference { referent, .. }
            | StructuralTypeShape::ElementView {
                element: referent, ..
            }
            | StructuralTypeShape::FixedArray {
                element: referent, ..
            } => type_contains_secret(module, types, cache, visiting, *referent),
            StructuralTypeShape::Record { fields, .. } => fields.iter().any(|field| {
                field_secrecy(module, field.id).is_secret()
                    || field.field_type.as_structural().is_some_and(|nested| {
                        type_contains_secret(module, types, cache, visiting, nested)
                    })
            }),
            StructuralTypeShape::Sum { cases } => cases.iter().any(|case| {
                case.fields.iter().any(|field| {
                    field_secrecy(module, field.id).is_secret()
                        || field.field_type.as_structural().is_some_and(|nested| {
                            type_contains_secret(module, types, cache, visiting, nested)
                        })
                })
            }),
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                fields.iter().any(|field| {
                    field_secrecy(module, field.id).is_secret()
                        || field.field_type.as_structural().is_some_and(|nested| {
                            type_contains_secret(module, types, cache, visiting, nested)
                        })
                }) || cases.iter().any(|case| {
                    case.fields.iter().any(|field| {
                        field_secrecy(module, field.id).is_secret()
                            || field.field_type.as_structural().is_some_and(|nested| {
                                type_contains_secret(module, types, cache, visiting, nested)
                            })
                    })
                })
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => false,
        }
    } else {
        false
    };
    visiting.pop();
    cache.insert(type_id, result);
    result
}

fn contains_public_data(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    type_id: StructuralTypeId,
) -> bool {
    let mut visiting = Vec::new();
    type_contains_public_data(module, types, &mut visiting, type_id)
}

fn type_contains_public_data(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    visiting: &mut Vec<StructuralTypeId>,
    type_id: StructuralTypeId,
) -> bool {
    if visiting.contains(&type_id) {
        return false;
    }
    visiting.push(type_id);
    let result = if let Some(decl) = types.find(type_id) {
        let field_has_public =
            |field: &terminal_psi::StructuralFieldDeclaration,
             visiting: &mut Vec<StructuralTypeId>| {
                if field.relevance.is_erased() {
                    return false;
                }
                match field.field_type.as_structural() {
                    Some(nested) => type_contains_public_data(module, types, visiting, nested),
                    None => field_secrecy(module, field.id).is_public(),
                }
            };
        match &decl.shape {
            StructuralTypeShape::PrimitiveScalar(_) => {
                primitive_secrecy(module, type_id).is_public()
            }
            StructuralTypeShape::Reference { referent, .. }
            | StructuralTypeShape::ElementView {
                element: referent, ..
            }
            | StructuralTypeShape::FixedArray {
                element: referent, ..
            } => type_contains_public_data(module, types, visiting, *referent),
            StructuralTypeShape::Record { fields, .. } => {
                fields.iter().any(|field| field_has_public(field, visiting))
            }
            StructuralTypeShape::Sum { cases } => {
                cases.len() > 1
                    || cases.iter().any(|case| {
                        case.fields
                            .iter()
                            .any(|field| field_has_public(field, visiting))
                    })
            }
            StructuralTypeShape::Mixed { fields, cases }
            | StructuralTypeShape::TargetSum { fields, cases, .. } => {
                cases.len() > 1
                    || fields.iter().any(|field| field_has_public(field, visiting))
                    || cases.iter().any(|case| {
                        case.fields
                            .iter()
                            .any(|field| field_has_public(field, visiting))
                    })
            }
            StructuralTypeShape::Opaque
            | StructuralTypeShape::BorrowingOpaque { .. }
            | StructuralTypeShape::ByteSequence(_)
            | StructuralTypeShape::AtomicCell(_)
            | StructuralTypeShape::TypeParameter => true,
        }
    } else {
        true
    };
    visiting.pop();
    result
}

fn contains_secret(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    cache: &mut HashMap<StructuralTypeId, bool>,
    type_id: StructuralTypeId,
) -> bool {
    let mut visiting = Vec::new();
    type_contains_secret(module, types, cache, &mut visiting, type_id)
}

fn path_leaf_secrecy(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<ScalarSecrecy> {
    let mut current = root_type;
    let mut last_field: Option<StructuralFieldId> = None;
    for segment in path {
        match segment {
            StructuralPathSegment::Referent => {
                let decl = types.find(current)?;
                let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                    return None;
                };
                current = referent;
                last_field = None;
            }
            StructuralPathSegment::Field(field_identity) => {
                let decl = types.find(current)?;
                let field = find_field_by_identity_in_decl(decl, *field_identity)?;
                if let Some(nested) = field.field_type.as_structural() {
                    current = nested;
                    last_field = None;
                } else {
                    last_field = Some(field.id);
                }
            }
            StructuralPathSegment::Case(_) => {}
            StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::AllElements => {
                let decl = types.find(current)?;
                let element = match decl.shape {
                    StructuralTypeShape::FixedArray { element, .. }
                    | StructuralTypeShape::ElementView { element, .. } => element,
                    StructuralTypeShape::Opaque
                    | StructuralTypeShape::BorrowingOpaque { .. }
                    | StructuralTypeShape::Reference { .. }
                    | StructuralTypeShape::PrimitiveScalar(_)
                    | StructuralTypeShape::ByteSequence(_)
                    | StructuralTypeShape::Record { .. }
                    | StructuralTypeShape::Sum { .. }
                    | StructuralTypeShape::Mixed { .. }
                    | StructuralTypeShape::TargetSum { .. }
                    | StructuralTypeShape::AtomicCell(_)
                    | StructuralTypeShape::TypeParameter => return None,
                };
                current = element;
                last_field = None;
            }
            StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => {
                return None;
            }
        }
    }
    if let Some(field_id) = last_field {
        return Some(field_secrecy(module, field_id));
    }
    let decl = types.find(current)?;
    if let StructuralTypeShape::PrimitiveScalar(_) = decl.shape {
        Some(primitive_secrecy(module, current))
    } else {
        None
    }
}

fn find_field_by_identity_in_decl(
    decl: &StructuralTypeDeclaration,
    field_identity: terminal_psi::TerminalIdentityIndex,
) -> Option<&terminal_psi::StructuralFieldDeclaration> {
    match &decl.shape {
        StructuralTypeShape::Record { fields, .. } => {
            fields.iter().find(|f| f.identity == field_identity)
        }
        StructuralTypeShape::Sum { cases } => cases
            .iter()
            .flat_map(|c| c.fields.iter())
            .find(|f| f.identity == field_identity),
        StructuralTypeShape::Mixed { fields, cases }
        | StructuralTypeShape::TargetSum { fields, cases, .. } => fields
            .iter()
            .find(|f| f.identity == field_identity)
            .or_else(|| {
                cases
                    .iter()
                    .flat_map(|c| c.fields.iter())
                    .find(|f| f.identity == field_identity)
            }),
        StructuralTypeShape::Opaque
        | StructuralTypeShape::BorrowingOpaque { .. }
        | StructuralTypeShape::Reference { .. }
        | StructuralTypeShape::PrimitiveScalar(_)
        | StructuralTypeShape::ByteSequence(_)
        | StructuralTypeShape::ElementView { .. }
        | StructuralTypeShape::FixedArray { .. }
        | StructuralTypeShape::AtomicCell(_)
        | StructuralTypeShape::TypeParameter => None,
    }
}

fn validate_machine(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    secret_cache: &mut HashMap<StructuralTypeId, bool>,
    machine: &TerminalMachine,
) -> SecretFlowResult {
    let mut values: HashMap<ValueId, ValueDeclaration> = HashMap::new();
    for &param in &machine.contract.parameters {
        values.insert(param.id, param);
    }
    for &param in &machine.contract.erased_scalar_formals {
        values.insert(param.id, param);
    }
    let mut blocks_by_id: HashMap<BlockId, &terminal_psi::Block> =
        HashMap::with_capacity(machine.blocks.len());
    for block in &machine.blocks {
        blocks_by_id.insert(block.id, block);
        for &param in &block.parameters {
            values.insert(param.id, param);
        }
        for &param in &block.erased_scalar_formals {
            values.insert(param.id, param);
        }
        for op in &block.operations {
            if let Some(scalar) = op.result.scalar() {
                values.insert(scalar.id, scalar);
            }
        }
    }

    let mut place_types: HashMap<PlaceId, StructuralTypeId> = HashMap::new();
    for param in &machine.contract.structural_parameters {
        place_types.insert(param.place, param.structural_type);
    }
    for block in &machine.blocks {
        for param in &block.structural_parameters {
            place_types.insert(param.place, param.structural_type);
        }
        for op in &block.operations {
            if let Some(result) = op.result.structural() {
                place_types.insert(result.place, result.structural_type);
            }
        }
    }

    let violate_op = |op_id: OperationId, detail: &'static str| SecretFlowViolation {
        machine: Some(machine.id),
        site: SecretFlowSite::Operation(op_id),
        detail,
    };
    let violate_block = |block_id: BlockId, detail: &'static str| SecretFlowViolation {
        machine: Some(machine.id),
        site: SecretFlowSite::Block(block_id),
        detail,
    };

    let secrecy_of = |id: ValueId| -> ScalarSecrecy {
        values
            .get(&id)
            .map_or(ScalarSecrecy::Public, |decl| decl.secrecy)
    };

    let check_public_indices =
        |op_id: OperationId, path: &[StructuralPathSegment]| -> SecretFlowResult {
            for segment in path {
                if let StructuralPathSegment::RuntimeIndex { index, .. } = segment
                    && secrecy_of(*index).is_secret()
                {
                    return Err(violate_op(
                        op_id,
                        "secret value cannot be used as a storage index",
                    ));
                }
            }
            Ok(())
        };

    let check_public_value =
        |op_id: OperationId, id: ValueId, detail: &'static str| -> SecretFlowResult {
            if secrecy_of(id).is_secret() {
                return Err(violate_op(op_id, detail));
            }
            Ok(())
        };

    // Feature availability is independent of data-oblivious execution.
    // Inspect each projected operand, including a destructive destination.
    let check_packed = |operation: &terminal_psi::Operation,
                        inputs: &[&terminal_psi::StructuralArgument],
                        cache: &mut HashMap<StructuralTypeId, bool>|
     -> SecretFlowResult {
        let result = operation.result.structural().ok_or_else(|| {
            violate_op(operation.id, "packed operation lacks its structural result")
        })?;
        if contains_secret(module, types, cache, result.structural_type) {
            return Err(violate_op(
                operation.id,
                "packed result requires an admitted secrecy contract",
            ));
        }
        for argument in inputs {
            check_public_indices(operation.id, &argument.path)?;
            let root = *place_types.get(&argument.place).ok_or_else(|| {
                violate_op(operation.id, "packed operand has no declared storage type")
            })?;
            // For a range without its own declaration, require the entire
            // underlying storage to be public.
            let projected = resolved_structural_type(types, root, &argument.path).unwrap_or(root);
            if contains_secret(module, types, cache, projected)
                || path_leaf_secrecy(module, types, root, &argument.path)
                    .is_some_and(|secrecy| secrecy.is_secret())
            {
                return Err(violate_op(
                    operation.id,
                    "packed operand requires an admitted secrecy contract",
                ));
            }
        }
        Ok(())
    };

    for block in &machine.blocks {
        for op in &block.operations {
            let op_id = op.id;
            let result_secrecy = op
                .result
                .scalar()
                .map_or(ScalarSecrecy::Public, |decl| decl.secrecy);

            match &op.kind {
                // Constants are always public.
                OperationKind::IntegerConstant { .. }
                | OperationKind::BooleanConstant { .. }
                | OperationKind::IeeeFloatConstant { .. }
                | OperationKind::CpuSupports { .. }
                | OperationKind::ReadScalarApplication { .. }
                | OperationKind::MachineAddress { .. } => {
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "constant or public query result cannot be secret without classification",
                        ));
                    }
                }

                // Explicit classification: carrier & qualifications preserved, result must be secret.
                OperationKind::ScalarClassify { value } => {
                    let Some(res) = op.result.scalar() else {
                        return Err(violate_op(
                            op_id,
                            "scalar classification requires scalar result",
                        ));
                    };
                    let Some(src) = values.get(value) else {
                        return Err(violate_op(
                            op_id,
                            "scalar classification names absent value",
                        ));
                    };
                    if src.scalar_type != res.scalar_type
                        || src.qualifications != res.qualifications
                        || !res.secrecy.is_secret()
                    {
                        return Err(violate_op(
                            op_id,
                            "scalar classification must preserve carrier and produce a secret scalar",
                        ));
                    }
                }

                // Explicit release: secret input -> matching public result (input remains secret elsewhere),
                // authenticated against the canonical Core `Declassification` boundary service.
                OperationKind::ScalarDeclassify { value, service } => {
                    let Some(service_id) = service else {
                        return Err(violate_op(
                            op_id,
                            "declassify requires the canonical Core Declassification service",
                        ));
                    };
                    if !module.is_core_declassification_service(*service_id) {
                        return Err(violate_op(
                            op_id,
                            "declassify service does not match Core `{omega}/language/core/secret.omg::Declassification`",
                        ));
                    }
                    let Some(res) = op.result.scalar() else {
                        return Err(violate_op(op_id, "declassify requires scalar result"));
                    };
                    let Some(src) = values.get(value) else {
                        return Err(violate_op(op_id, "declassify names absent value"));
                    };
                    if !src.secrecy.is_secret()
                        || src.scalar_type != res.scalar_type
                        || src.qualifications != res.qualifications
                        || !res.secrecy.is_public()
                    {
                        return Err(violate_op(
                            op_id,
                            "declassify requires a secret scalar and returns its public carrier",
                        ));
                    }
                }

                // Eager branchless selection: secrecy joins condition and both alternatives.
                OperationKind::ScalarSelect {
                    condition,
                    when_true,
                    when_false,
                } => {
                    let Some(res) = op.result.scalar() else {
                        return Err(violate_op(op_id, "select requires a scalar result"));
                    };
                    let (Some(cond_decl), Some(true_decl), Some(false_decl)) = (
                        values.get(condition),
                        values.get(when_true),
                        values.get(when_false),
                    ) else {
                        return Err(violate_op(op_id, "select names an absent scalar operand"));
                    };
                    if !matches!(
                        cond_decl.scalar_type,
                        ScalarType::BooleanBits(_) | ScalarType::UnsizedBoolean
                    ) {
                        return Err(violate_op(op_id, "select flag must be a Boolean scalar"));
                    }
                    if true_decl.scalar_type != res.scalar_type
                        || false_decl.scalar_type != res.scalar_type
                    {
                        return Err(violate_op(
                            op_id,
                            "select alternatives must match the declared scalar result carrier",
                        ));
                    }
                    let expected = cond_decl
                        .secrecy
                        .join(true_decl.secrecy)
                        .join(false_decl.secrecy);
                    if result_secrecy != expected {
                        return Err(violate_op(
                            op_id,
                            "select result secrecy must match the join of its flag and alternatives",
                        ));
                    }
                }

                // Zero-copy public->secret reclassification of shared element views or consumed owned arrays.
                OperationKind::ReclassifyStorage { source } => {
                    check_public_indices(op_id, &source.path)?;
                    let Some(result) = op.result.structural() else {
                        return Err(violate_op(
                            op_id,
                            "reclassify storage requires a structural result",
                        ));
                    };
                    let Some(&src_root_ty) = place_types.get(&source.place) else {
                        return Err(violate_op(
                            op_id,
                            "reclassify storage source has no declared type",
                        ));
                    };
                    let Some(src_ty) = resolved_structural_type(types, src_root_ty, &source.path)
                    else {
                        return Err(violate_op(
                            op_id,
                            "reclassify storage source path has no declared type",
                        ));
                    };
                    let (Some(src_decl), Some(dst_decl)) =
                        (types.find(src_ty), types.find(result.structural_type))
                    else {
                        return Err(violate_op(
                            op_id,
                            "reclassify storage refers to an absent structural type",
                        ));
                    };
                    let valid_pair = match (&src_decl.shape, &dst_decl.shape) {
                        (
                            StructuralTypeShape::ElementView {
                                element: src_elem,
                                access: None | Some(StructuralAccess::SharedBorrow),
                            },
                            StructuralTypeShape::ElementView {
                                element: dst_elem,
                                access: None | Some(StructuralAccess::SharedBorrow),
                            },
                        ) => {
                            source.access == StructuralAccess::SharedBorrow
                                && valid_public_to_secret_element_pair(
                                    module, types, *src_elem, *dst_elem,
                                )
                        }
                        (
                            StructuralTypeShape::ByteSequence(carrier),
                            StructuralTypeShape::ElementView {
                                element: dst_elem,
                                access: None | Some(StructuralAccess::SharedBorrow),
                            },
                        ) if carrier.is_shared_readable_view() => {
                            let u8_type = semantic_vocabulary::ScalarType::Integer(
                                semantic_vocabulary::IntegerType::new(
                                    semantic_vocabulary::IntegerSign::Unsigned,
                                    8,
                                )
                                .expect("u8 is valid"),
                            );
                            source.access == StructuralAccess::SharedBorrow
                                && types.find(*dst_elem).is_some_and(|decl| {
                                    decl.shape == StructuralTypeShape::PrimitiveScalar(u8_type)
                                })
                                && primitive_secrecy(module, *dst_elem).is_secret()
                                && crate::scalars::scalar_qualifications::primitive_qualifications(
                                    module, *dst_elem,
                                )
                                .is_empty()
                        }
                        (
                            StructuralTypeShape::FixedArray {
                                element: src_elem,
                                length: src_len,
                            },
                            StructuralTypeShape::FixedArray {
                                element: dst_elem,
                                length: dst_len,
                            },
                        ) => {
                            source.access == StructuralAccess::Owned
                                && src_len == dst_len
                                && valid_public_to_secret_element_pair(
                                    module, types, *src_elem, *dst_elem,
                                )
                        }
                        _ => false,
                    };
                    if !valid_pair {
                        return Err(violate_op(
                            op_id,
                            "storage reclassification only admits public-to-secret shared slices or consumed owned arrays",
                        ));
                    }
                }

                // Permitted unary scalar ops on public or secret scalars.
                OperationKind::BooleanNot { operand }
                | OperationKind::IntegerBitwiseNot { operand }
                | OperationKind::IntegerWiden { operand }
                | OperationKind::IntegerExactCast { operand, .. } => {
                    if result_secrecy != secrecy_of(*operand) {
                        return Err(violate_op(
                            op_id,
                            "scalar unary operation or conversion cannot alter secrecy",
                        ));
                    }
                }

                // Permitted binary scalar ops on public or secret scalars (mixed public+secret -> secret).
                OperationKind::BooleanEqual { left, right }
                | OperationKind::IntegerEqual { left, right }
                | OperationKind::IntegerLessThan { left, right }
                | OperationKind::IntegerLessOrEqual { left, right }
                | OperationKind::IntegerBitwiseAnd { left, right }
                | OperationKind::IntegerBitwiseOr { left, right }
                | OperationKind::IntegerBitwiseXor { left, right }
                | OperationKind::WrappingIntegerAdd { left, right }
                | OperationKind::WrappingIntegerSubtract { left, right }
                | OperationKind::WrappingIntegerMultiply { left, right }
                | OperationKind::ExactIntegerAdd { left, right, .. }
                | OperationKind::ExactIntegerSubtract { left, right, .. }
                | OperationKind::ExactIntegerMultiply { left, right, .. } => {
                    let expected = secrecy_of(*left).join(secrecy_of(*right));
                    if result_secrecy != expected {
                        return Err(violate_op(
                            op_id,
                            "scalar binary operation must preserve secrecy of its operands",
                        ));
                    }
                }

                // Shifts: count MUST be public; value may be secret (result matches value).
                OperationKind::WrappingIntegerShiftLeft { value, count }
                | OperationKind::WrappingIntegerShiftRight { value, count }
                | OperationKind::ExactIntegerShiftLeft { value, count, .. }
                | OperationKind::ExactIntegerShiftRight { value, count, .. } => {
                    check_public_value(op_id, *count, "shift count cannot be secret")?;
                    if result_secrecy != secrecy_of(*value) {
                        return Err(violate_op(
                            op_id,
                            "shift result must preserve secrecy of its shifted operand",
                        ));
                    }
                }

                // Division and remainder: forbidden on secrets.
                OperationKind::ExactIntegerDivide { left, right, .. }
                | OperationKind::ExactIntegerRemainder { left, right, .. }
                | OperationKind::WrappingIntegerDivide { left, right, .. }
                | OperationKind::WrappingIntegerRemainder { left, right, .. }
                | OperationKind::SaturatingIntegerDivide { left, right, .. }
                | OperationKind::SaturatingIntegerRemainder { left, right, .. } => {
                    check_public_value(
                        op_id,
                        *left,
                        "division or remainder cannot operate on secret values",
                    )?;
                    check_public_value(
                        op_id,
                        *right,
                        "division or remainder cannot operate on secret values",
                    )?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "division or remainder cannot produce a secret value",
                        ));
                    }
                }

                // Saturating arithmetic & bit-scan/popcnt/float/representation-view: unsupported on secrets (fail closed).
                OperationKind::SaturatingIntegerAdd { left, right }
                | OperationKind::SaturatingIntegerSubtract { left, right }
                | OperationKind::SaturatingIntegerMultiply { left, right }
                | OperationKind::IeeeFloatCompare { left, right, .. } => {
                    check_public_value(
                        op_id,
                        *left,
                        "operation is not supported on secret scalars",
                    )?;
                    check_public_value(
                        op_id,
                        *right,
                        "operation is not supported on secret scalars",
                    )?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "operation cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::NearestIeeeFloatFusedMultiplyAdd {
                    left,
                    right,
                    addend,
                } => {
                    check_public_value(
                        op_id,
                        *left,
                        "floating-point operation cannot use secret values",
                    )?;
                    check_public_value(
                        op_id,
                        *right,
                        "floating-point operation cannot use secret values",
                    )?;
                    check_public_value(
                        op_id,
                        *addend,
                        "floating-point operation cannot use secret values",
                    )?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "floating-point operation cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::IntegerBitOp { operand, .. }
                | OperationKind::ScalarRepresentationView { operand, .. } => {
                    check_public_value(
                        op_id,
                        *operand,
                        "representation view or bit operation is not supported on secret scalars",
                    )?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "representation view or bit operation cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::FloatResultPolicy { policy } => {
                    let raw = match policy {
                        terminal_psi::FloatResultPolicy::Saturating { raw_result, .. }
                        | terminal_psi::FloatResultPolicy::Trapping { raw_result } => *raw_result,
                    };
                    check_public_value(op_id, raw, "float result policy cannot use secret values")?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "float result policy cannot produce a secret scalar",
                        ));
                    }
                }

                // Trapping integer arithmetic and conversions: secret-dependent traps are forbidden.
                OperationKind::TrappingInteger { operation } => {
                    match *operation {
                        terminal_psi::TrappingIntegerOperation::Add { left, right }
                        | terminal_psi::TrappingIntegerOperation::Subtract { left, right }
                        | terminal_psi::TrappingIntegerOperation::Multiply { left, right }
                        | terminal_psi::TrappingIntegerOperation::Divide { left, right }
                        | terminal_psi::TrappingIntegerOperation::Remainder { left, right } => {
                            check_public_value(
                                op_id,
                                left,
                                "trapping arithmetic cannot depend on a secret value",
                            )?;
                            check_public_value(
                                op_id,
                                right,
                                "trapping arithmetic cannot depend on a secret value",
                            )?;
                        }
                        terminal_psi::TrappingIntegerOperation::ShiftLeft { value, count }
                        | terminal_psi::TrappingIntegerOperation::ShiftRight { value, count } => {
                            check_public_value(
                                op_id,
                                value,
                                "trapping shift cannot depend on a secret value",
                            )?;
                            check_public_value(
                                op_id,
                                count,
                                "trapping shift cannot depend on a secret value",
                            )?;
                        }
                        terminal_psi::TrappingIntegerOperation::Convert { operand } => {
                            check_public_value(
                                op_id,
                                operand,
                                "trapping conversion cannot depend on a secret value",
                            )?;
                        }
                    }
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "trapping arithmetic cannot produce a secret value",
                        ));
                    }
                }

                // Primitive local storage & reads/writes.
                OperationKind::EstablishPrimitiveLocal { value, .. } => {
                    let Some(result) = op.result.structural() else {
                        return Err(violate_op(
                            op_id,
                            "primitive local requires a structural result",
                        ));
                    };
                    let expected = primitive_secrecy(module, result.structural_type);
                    if secrecy_of(*value) != expected {
                        return Err(violate_op(
                            op_id,
                            "primitive local initialization must preserve secrecy",
                        ));
                    }
                }
                OperationKind::PrimitiveScalarRead { source, path }
                | OperationKind::StructuralLeafCopy { source, path } => {
                    check_public_indices(op_id, path)?;
                    if let Some(&root_ty) = place_types.get(source)
                        && let Some(expected) = path_leaf_secrecy(module, types, root_ty, path)
                        && result_secrecy != expected
                    {
                        return Err(violate_op(
                            op_id,
                            "scalar storage read must preserve leaf secrecy",
                        ));
                    }
                }
                OperationKind::ScalarStructuralField { field, .. } => {
                    if result_secrecy != field_secrecy(module, *field) {
                        return Err(violate_op(
                            op_id,
                            "scalar field read must preserve field secrecy",
                        ));
                    }
                }
                OperationKind::WriteOnlyPrimitiveStore {
                    destination,
                    path,
                    value,
                    ..
                } => {
                    check_public_indices(op_id, path)?;
                    if let Some(&root_ty) = place_types.get(destination)
                        && let Some(expected) = path_leaf_secrecy(module, types, root_ty, path)
                        && secrecy_of(*value) != expected
                    {
                        return Err(violate_op(
                            op_id,
                            "primitive store must preserve target secrecy",
                        ));
                    }
                }
                OperationKind::StructuralScalarFieldStore {
                    path, field, value, ..
                } => {
                    check_public_indices(op_id, path)?;
                    if secrecy_of(*value) != field_secrecy(module, *field) {
                        return Err(violate_op(
                            op_id,
                            "scalar field store must preserve field secrecy",
                        ));
                    }
                }
                OperationKind::EstablishRecord { fields }
                | OperationKind::EstablishStructuralCase { fields, .. } => {
                    for init in fields {
                        match &init.value {
                            terminal_psi::RecordFieldValue::Scalar { value, .. }
                            | terminal_psi::RecordFieldValue::PendingScalar { value } => {
                                if secrecy_of(*value) != field_secrecy(module, init.field) {
                                    return Err(violate_op(
                                        op_id,
                                        "record or case scalar initializer must preserve field secrecy",
                                    ));
                                }
                            }
                            terminal_psi::RecordFieldValue::Structural(arg) => {
                                check_public_indices(op_id, &arg.path)?;
                            }
                            terminal_psi::RecordFieldValue::Uninitialized => {}
                        }
                    }
                }
                OperationKind::EstablishScalarCase { fields, .. } => {
                    for init in fields {
                        if secrecy_of(init.value) != field_secrecy(module, init.field) {
                            return Err(violate_op(
                                op_id,
                                "scalar case initializer must preserve field secrecy",
                            ));
                        }
                    }
                }
                OperationKind::EstablishScalarArray { elements } => {
                    if let Some(result) = op.result.structural()
                        && let Some(decl) = types.find(result.structural_type)
                        && let StructuralTypeShape::FixedArray { element, .. } = decl.shape
                    {
                        let expected = primitive_secrecy(module, element);
                        for &element_val in elements {
                            if secrecy_of(element_val) != expected {
                                return Err(violate_op(
                                    op_id,
                                    "array element initializer must preserve element secrecy",
                                ));
                            }
                        }
                    }
                }

                // Element views and fixed arrays: public lengths, public indices, secret elements preserved.
                OperationKind::ElementViewLength { source }
                | OperationKind::FixedArrayLength { source } => {
                    check_public_indices(op_id, &source.path)?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "slice or array length is public and cannot carry secret classification",
                        ));
                    }
                }
                OperationKind::ElementViewRead {
                    source,
                    index,
                    path,
                    ..
                } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_indices(op_id, path)?;
                    check_public_value(op_id, *index, "slice index cannot be secret")?;
                    if let Some(&root_ty) = place_types.get(&source.place)
                        && let Some(view_ty) =
                            resolved_structural_type(types, root_ty, &source.path)
                        && let Some(decl) = types.find(view_ty)
                        && let StructuralTypeShape::ElementView { element, .. } = decl.shape
                    {
                        let expected = if path.is_empty() {
                            Some(primitive_secrecy(module, element))
                        } else {
                            path_leaf_secrecy(module, types, element, path)
                        };
                        if let Some(expected) = expected
                            && result_secrecy != expected
                        {
                            return Err(violate_op(
                                op_id,
                                "slice element read must preserve element secrecy",
                            ));
                        }
                    }
                }
                OperationKind::ElementViewWrite {
                    destination,
                    index,
                    value,
                    ..
                } => {
                    check_public_indices(op_id, &destination.path)?;
                    check_public_value(op_id, *index, "slice write index cannot be secret")?;
                    if let Some(&root_ty) = place_types.get(&destination.place)
                        && let Some(view_ty) =
                            resolved_structural_type(types, root_ty, &destination.path)
                        && let Some(decl) = types.find(view_ty)
                        && let StructuralTypeShape::ElementView { element, .. } = decl.shape
                        && matches!(
                            types.find(element).map(|row| &row.shape),
                            Some(StructuralTypeShape::PrimitiveScalar(_))
                        )
                        && secrecy_of(*value) != primitive_secrecy(module, element)
                    {
                        return Err(violate_op(
                            op_id,
                            "slice element write must preserve element secrecy",
                        ));
                    }
                }
                OperationKind::ElementViewSubslice {
                    source, start, end, ..
                } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_value(op_id, *start, "subslice start cannot be secret")?;
                    check_public_value(op_id, *end, "subslice end cannot be secret")?;
                }
                OperationKind::ElementViewFixedArray { source, length, .. } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_value(
                        op_id,
                        *length,
                        "fixed-array window length cannot be secret",
                    )?;
                }
                OperationKind::EstablishElementView { source, .. }
                | OperationKind::EstablishMutableElementView { source, .. } => {
                    check_public_indices(op_id, &source.path)?;
                }

                // References and recasts: reject secret-exposing raw/reinterpreted views and secret offsets.
                OperationKind::EstablishReference { source, storage } => {
                    check_public_indices(op_id, &source.path)?;
                    if let Some(view) = storage {
                        check_public_value(
                            op_id,
                            view.byte_offset,
                            "reference byte offset cannot be secret",
                        )?;
                        if let Some((end, _)) = view.window_end {
                            check_public_value(
                                op_id,
                                end,
                                "reference window end cannot be secret",
                            )?;
                        }
                        if let Some(&src_root_ty) = place_types.get(&source.place)
                            && let Some(src_ty) =
                                resolved_structural_type(types, src_root_ty, &source.path)
                            && contains_secret(module, types, secret_cache, src_ty)
                        {
                            return Err(violate_op(
                                op_id,
                                "cannot form a reinterpreted or raw byte view over secret storage",
                            ));
                        }
                        if let Some(result) = op.result.structural()
                            && contains_secret(module, types, secret_cache, result.structural_type)
                        {
                            return Err(violate_op(
                                op_id,
                                "cannot form a reinterpreted view into secret storage",
                            ));
                        }
                    }
                }
                OperationKind::EstablishAccessReference { source, .. }
                | OperationKind::UpgradeMutability { source } => {
                    check_public_indices(op_id, &source.path)?;
                }

                // Raw byte sequence operations: cannot touch secret-containing storage or secret indices.
                OperationKind::ByteSequenceRead { source, index, .. } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_value(op_id, *index, "byte sequence index cannot be secret")?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "raw byte sequence read cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::ByteSequenceWrite {
                    destination,
                    index,
                    value,
                    ..
                } => {
                    check_public_indices(op_id, &destination.path)?;
                    check_public_value(
                        op_id,
                        *index,
                        "byte sequence write index cannot be secret",
                    )?;
                    check_public_value(
                        op_id,
                        *value,
                        "secret scalar cannot be written into a public byte sequence",
                    )?;
                }
                OperationKind::ByteSequenceSubslice {
                    source, start, end, ..
                } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_value(op_id, *start, "byte subslice start cannot be secret")?;
                    check_public_value(op_id, *end, "byte subslice end cannot be secret")?;
                }
                OperationKind::StructuralByteSequenceFieldByteStore {
                    path, index, value, ..
                } => {
                    check_public_indices(op_id, path)?;
                    check_public_value(op_id, *index, "byte field index cannot be secret")?;
                    check_public_value(
                        op_id,
                        *value,
                        "secret scalar cannot be written into a public byte field",
                    )?;
                }
                OperationKind::StructuralByteSequenceFieldRead { path, index, .. } => {
                    check_public_indices(op_id, path)?;
                    check_public_value(op_id, *index, "byte field index cannot be secret")?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "byte sequence field read cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::ByteSequenceLength { source } => {
                    check_public_indices(op_id, &source.path)?;
                }
                OperationKind::StructuralByteSequenceFieldLength { path, .. }
                | OperationKind::StructuralByteSequenceFieldStore { path, .. }
                | OperationKind::StructuralByteViewFieldStore { path, .. }
                | OperationKind::ReleaseReference { path, .. }
                | OperationKind::MoveStructuralField { path, .. }
                | OperationKind::StructuralCaseMembership { path, .. } => {
                    check_public_indices(op_id, path)?;
                }
                OperationKind::StoreStructuralField { path, value, .. } => {
                    check_public_indices(op_id, path)?;
                    check_public_indices(op_id, &value.path)?;
                }
                OperationKind::MoveStructuralValue { source }
                | OperationKind::DecomposeStructuralValue { subject: source }
                | OperationKind::TransformContent { source, .. } => {
                    check_public_indices(op_id, &source.path)?;
                }
                OperationKind::EstablishStructuralArray { elements } => {
                    for element in elements {
                        check_public_indices(op_id, &element.path)?;
                    }
                }
                OperationKind::EstablishZeroedStructural {}
                | OperationKind::EstablishStructuralLocal {}
                | OperationKind::EstablishTrivialAffineLocal { .. }
                | OperationKind::EstablishNativeCodeLayout { .. }
                | OperationKind::EstablishByteSequenceLiteral { .. }
                | OperationKind::EstablishByteSequenceConcatenation { .. }
                | OperationKind::ByteSequenceStore { .. }
                | OperationKind::ByteSequencePredicate { .. }
                | OperationKind::ByteSequenceEqual { .. }
                | OperationKind::StructuralCaseLeafCopy { .. }
                | OperationKind::AtomicFence { .. } => {}

                // Native addresses, activation claims, atomics, hardware, packed SIMD: forbid secret inputs/storage.
                OperationKind::BorrowAt {
                    address,
                    element_count,
                } => {
                    check_public_value(op_id, *address, "native borrow address cannot be secret")?;
                    if let Some(count) = element_count {
                        check_public_value(
                            op_id,
                            *count,
                            "native slice element count cannot be secret",
                        )?;
                    }
                }
                OperationKind::StorageAddress { source }
                | OperationKind::StorageAlignment { source } => {
                    check_public_indices(op_id, &source.path)?;
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "storage address or alignment query cannot be secret",
                        ));
                    }
                }
                OperationKind::EstablishActivationClaim { committed, .. } => {
                    check_public_value(
                        op_id,
                        *committed,
                        "activation claim size cannot be secret",
                    )?;
                }
                OperationKind::SplitActivationClaim {
                    source,
                    committed_at,
                    ..
                } => {
                    check_public_indices(op_id, &source.path)?;
                    check_public_value(
                        op_id,
                        *committed_at,
                        "activation claim split point cannot be secret",
                    )?;
                }
                OperationKind::ReleaseActivationClaim { source, .. } => {
                    check_public_indices(op_id, &source.path)?;
                }
                OperationKind::MergeActivationClaim { lower, upper, .. } => {
                    check_public_indices(op_id, &lower.path)?;
                    check_public_indices(op_id, &upper.path)?;
                }
                OperationKind::AtomicAccess { place, path, .. } => {
                    check_public_indices(op_id, path)?;
                    if let Some(&root_ty) = place_types.get(place)
                        && contains_secret(module, types, secret_cache, root_ty)
                    {
                        return Err(violate_op(
                            op_id,
                            "atomic access is not supported on secret storage",
                        ));
                    }
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "atomic access cannot produce a secret scalar",
                        ));
                    }
                }
                OperationKind::PortWrite { .. } => {}
                OperationKind::ActivateTaskRegister {
                    gdt,
                    task_state,
                    selector,
                    scratch,
                    ..
                } => {
                    check_public_indices(op_id, &gdt.path)?;
                    check_public_indices(op_id, &task_state.path)?;
                    check_public_indices(op_id, &scratch.path)?;
                    check_public_value(op_id, *selector, "task selector cannot be secret")?;
                }
                OperationKind::ReloadSegmentDescriptors {
                    gdt,
                    selector,
                    scratch,
                    ..
                } => {
                    check_public_indices(op_id, &gdt.path)?;
                    check_public_indices(op_id, &scratch.path)?;
                    check_public_value(op_id, *selector, "segment selector cannot be secret")?;
                }
                OperationKind::GlobalDescriptorTable { source, .. }
                | OperationKind::FxState { source, .. } => {
                    check_public_indices(op_id, &source.path)?;
                }
                OperationKind::PackedIntegerUnary { source, .. }
                | OperationKind::PackedFloatUnary { source, .. } => {
                    check_packed(op, &[source], secret_cache)?;
                }
                OperationKind::PackedIntegerBinary { left, right, .. }
                | OperationKind::PackedFloatBinary { left, right, .. } => {
                    check_packed(op, &[left, right], secret_cache)?;
                }
                OperationKind::PackedIntegerTernary { a, b, c, .. }
                | OperationKind::PackedFloatTernary { a, b, c, .. } => {
                    check_packed(op, &[a, b, c], secret_cache)?;
                }
                OperationKind::RegisterAccess { event, .. } => {
                    for &value_id in event.inputs() {
                        check_public_value(
                            op_id,
                            value_id,
                            "hardware register access cannot use a secret value",
                        )?;
                    }
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "hardware register access cannot produce a secret value",
                        ));
                    }
                }
                OperationKind::ReadTaskRegister { .. }
                | OperationKind::ReadSegmentSelector { .. }
                | OperationKind::SelectMachine { .. } => {
                    if result_secrecy.is_secret() {
                        return Err(violate_op(
                            op_id,
                            "hardware register or machine selection cannot be secret",
                        ));
                    }
                }

                // Direct and indirect calls: preserve scalar parameter & return secrecy.
                OperationKind::Call {
                    callee, arguments, ..
                } => {
                    validate_direct_call_secrecy(
                        module,
                        *callee,
                        op.required_contract,
                        arguments,
                        &[],
                        op.result.scalar(),
                        &secrecy_of,
                        op_id,
                        &violate_op,
                    )?;
                }
                OperationKind::CallUnit {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                }
                | OperationKind::CallStructuralScalar {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                }
                | OperationKind::CallStructuralWithScalarArguments {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    validate_direct_call_secrecy(
                        module,
                        *callee,
                        op.required_contract,
                        arguments,
                        structural_arguments,
                        op.result.scalar(),
                        &secrecy_of,
                        op_id,
                        &violate_op,
                    )?;
                }
                OperationKind::CallStructural {
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        check_public_indices(op_id, &arg.path)?;
                    }
                }
                OperationKind::CallMachine {
                    callee,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    check_public_value(
                        op_id,
                        *callee,
                        "indirect call target cannot depend on a secret",
                    )?;
                    for arg in structural_arguments {
                        check_public_indices(op_id, &arg.path)?;
                    }
                    if let Some(callee_decl) = values.get(callee)
                        && let semantic_vocabulary::ScalarType::Callable(contract_id) =
                            callee_decl.scalar_type
                        && let Some(contract) = module.execution.callables.contract(contract_id)
                    {
                        if arguments.len() != contract.scalar_parameters.len() {
                            return Err(violate_op(
                                op_id,
                                "indirect call scalar argument count does not match callable contract",
                            ));
                        }
                        for (&actual, formal) in arguments.iter().zip(&contract.scalar_parameters) {
                            if secrecy_of(actual) != formal.secrecy {
                                return Err(violate_op(
                                    op_id,
                                    "indirect call scalar argument secrecy does not match callable contract",
                                ));
                            }
                        }
                        if let (Some(actual), terminal_psi::BoundaryMachineResult::Scalar(formal)) =
                            (op.result.scalar(), &contract.result)
                            && actual.secrecy != formal.secrecy
                        {
                            return Err(violate_op(
                                op_id,
                                "indirect call scalar result secrecy does not match callable contract",
                            ));
                        }
                    }
                }
                OperationKind::BoundaryCall {
                    boundary,
                    arguments,
                    structural_arguments,
                    ..
                } => {
                    for arg in structural_arguments {
                        check_public_indices(op_id, &arg.path)?;
                    }
                    let Some(decl) = module.boundary_machine(*boundary) else {
                        return Err(violate_op(
                            op_id,
                            "boundary call targets an absent declaration",
                        ));
                    };
                    if arguments.len() != decl.scalar_parameters.len() {
                        return Err(violate_op(
                            op_id,
                            "boundary call scalar argument count does not match declaration",
                        ));
                    }
                    let mut touches_secret = !decl.scalar_secret_parameters.is_empty();
                    for (index, &arg) in arguments.iter().enumerate() {
                        let actual_secrecy = secrecy_of(arg);
                        let expected_secrecy = decl.scalar_parameter_secrecy(index);
                        if actual_secrecy != expected_secrecy {
                            return Err(violate_op(
                                op_id,
                                "boundary call scalar argument secrecy does not match declared contract",
                            ));
                        }
                        if actual_secrecy.is_secret() {
                            touches_secret = true;
                        }
                    }
                    for (arg, formal) in
                        structural_arguments.iter().zip(&decl.structural_parameters)
                    {
                        let formal_secret =
                            contains_secret(module, types, secret_cache, formal.structural_type);
                        if formal_secret {
                            touches_secret = true;
                        }
                        if let Some(&root_ty) = place_types.get(&arg.place)
                            && let Some(arg_ty) =
                                resolved_structural_type(types, root_ty, &arg.path)
                        {
                            let actual_secret =
                                contains_secret(module, types, secret_cache, arg_ty);
                            if actual_secret != formal_secret {
                                return Err(violate_op(
                                    op_id,
                                    "boundary call structural argument secrecy does not match declared contract",
                                ));
                            }
                        }
                    }
                    match (op.result.scalar(), &decl.result) {
                        (Some(actual), terminal_psi::BoundaryMachineResult::Scalar(formal)) => {
                            if actual.secrecy != formal.secrecy {
                                return Err(violate_op(
                                    op_id,
                                    "boundary call scalar result secrecy does not match declaration",
                                ));
                            }
                            if formal.secrecy.is_secret() {
                                touches_secret = true;
                            }
                        }
                        (None, terminal_psi::BoundaryMachineResult::Structural(formal))
                            if contains_secret(
                                module,
                                types,
                                secret_cache,
                                formal.structural_type,
                            ) =>
                        {
                            touches_secret = true;
                        }
                        (None, terminal_psi::BoundaryMachineResult::Structural(_))
                        | (None, terminal_psi::BoundaryMachineResult::Unit)
                        | (Some(_), terminal_psi::BoundaryMachineResult::Structural(_))
                        | (Some(_), terminal_psi::BoundaryMachineResult::Unit)
                        | (None, terminal_psi::BoundaryMachineResult::Scalar(_)) => {}
                    }
                    if touches_secret {
                        if decl.declaration.is_none() {
                            return Err(violate_op(
                                op_id,
                                "opaque boundary call with secret data requires an admitted secrecy contract",
                            ));
                        }
                        let has_secret_input = !decl.scalar_secret_parameters.is_empty()
                            || decl.structural_parameters.iter().any(|formal| {
                                contains_secret(module, types, secret_cache, formal.structural_type)
                            });
                        let has_public_output = match &decl.result {
                            terminal_psi::BoundaryMachineResult::Unit => false,
                            terminal_psi::BoundaryMachineResult::Scalar(formal) => {
                                formal.secrecy.is_public()
                            }
                            terminal_psi::BoundaryMachineResult::Structural(formal) => {
                                contains_public_data(module, types, formal.structural_type)
                            }
                        };
                        let has_public_mutable_write =
                            decl.structural_parameters.iter().any(|formal| {
                                formal.access == StructuralAccess::MutableBorrow
                                    && contains_public_data(module, types, formal.structural_type)
                            });
                        if has_secret_input && (has_public_output || has_public_mutable_write) {
                            let ceiling_has_declassification = decl
                                .published_service_ceiling
                                .iter()
                                .any(|&sid| module.is_core_declassification_service(sid));
                            let fixed_has_declassification = decl
                                .service_reach_is_installation_bound
                                || decl
                                    .fixed_service_reach
                                    .iter()
                                    .any(|&sid| module.is_core_declassification_service(sid));
                            if !ceiling_has_declassification || !fixed_has_declassification {
                                return Err(violate_op(
                                    op_id,
                                    "opaque boundary with secret input and public output or mutable write requires explicit Declassification reach",
                                ));
                            }
                        }
                    }
                }
            }
        }

        // Terminator checks: no secret branches, exact secrecy match on joins/loops/returns.
        match &block.terminator {
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
            } => {
                if secrecy_of(*condition).is_secret() {
                    return Err(violate_block(
                        block.id,
                        "conditional branch cannot depend on a secret Boolean",
                    ));
                }
                validate_edge_secrecy(
                    &blocks_by_id,
                    when_true.target,
                    &when_true.arguments,
                    &secrecy_of,
                    block.id,
                    &violate_block,
                )?;
                validate_edge_secrecy(
                    &blocks_by_id,
                    when_false.target,
                    &when_false.arguments,
                    &secrecy_of,
                    block.id,
                    &violate_block,
                )?;
            }
            Terminator::Jump {
                target, arguments, ..
            } => {
                validate_edge_secrecy(
                    &blocks_by_id,
                    *target,
                    arguments,
                    &secrecy_of,
                    block.id,
                    &violate_block,
                )?;
            }
            Terminator::StructuralCase { cases, .. } => {
                for edge in cases {
                    if let Some(target_block) = blocks_by_id.get(&edge.target) {
                        for (&payload_field, formal) in
                            edge.payload_fields.iter().zip(&target_block.parameters)
                        {
                            if field_secrecy(module, payload_field) != formal.secrecy {
                                return Err(violate_block(
                                    block.id,
                                    "structural case payload field secrecy does not match block parameter",
                                ));
                            }
                        }
                    }
                }
            }
            Terminator::Return { value, .. } => {
                if let TerminalMachineResult::Scalar(expected) = machine.contract.result
                    && secrecy_of(*value) != expected.secrecy
                {
                    return Err(violate_block(
                        block.id,
                        "returned scalar secrecy does not match machine signature",
                    ));
                }
            }
            Terminator::ReturnStructural { source, .. } => {
                if let TerminalMachineResult::Structural(expected) = &machine.contract.result
                    && let Some(&actual_ty) = place_types.get(source)
                    && contains_secret(module, types, secret_cache, actual_ty)
                        != contains_secret(module, types, secret_cache, expected.structural_type)
                {
                    return Err(violate_block(
                        block.id,
                        "returned structural secrecy does not match machine signature",
                    ));
                }
            }
            Terminator::InvokeNoNormal {
                callee,
                required_contract,
                arguments,
                structural_arguments,
                ..
            } => {
                for arg in structural_arguments {
                    for segment in &arg.path {
                        if let StructuralPathSegment::RuntimeIndex { index, .. } = segment
                            && secrecy_of(*index).is_secret()
                        {
                            return Err(violate_block(
                                block.id,
                                "secret value cannot be used as a call argument index",
                            ));
                        }
                    }
                }
                if let Some(contract) =
                    module.invocation_machine_contract(*callee, *required_contract)
                {
                    for (&actual, formal) in arguments.iter().zip(&contract.parameters) {
                        if secrecy_of(actual) != formal.secrecy {
                            return Err(violate_block(
                                block.id,
                                "call argument secrecy does not match callee parameter",
                            ));
                        }
                    }
                }
            }
            Terminator::ReturnUnit { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::ExternalCompletion { .. }
            | Terminator::PrivilegeExit { .. } => {}
        }
    }

    Ok(())
}

fn valid_public_to_secret_element_pair(
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    src_elem: StructuralTypeId,
    dst_elem: StructuralTypeId,
) -> bool {
    let (Some(src), Some(dst)) = (types.find(src_elem), types.find(dst_elem)) else {
        return false;
    };
    let (
        StructuralTypeShape::PrimitiveScalar(src_scalar),
        StructuralTypeShape::PrimitiveScalar(dst_scalar),
    ) = (src.shape.clone(), dst.shape.clone())
    else {
        return false;
    };
    src_scalar == dst_scalar
        && crate::scalars::scalar_qualifications::primitive_qualifications(module, src_elem)
            == crate::scalars::scalar_qualifications::primitive_qualifications(module, dst_elem)
        && primitive_secrecy(module, src_elem).is_public()
        && primitive_secrecy(module, dst_elem).is_secret()
}

fn resolved_structural_type(
    types: &StructuralTypeIndex<'_>,
    root_type: StructuralTypeId,
    path: &[StructuralPathSegment],
) -> Option<StructuralTypeId> {
    let mut current = root_type;
    for segment in path {
        let decl = types.find(current)?;
        match segment {
            StructuralPathSegment::Referent => {
                let StructuralTypeShape::Reference { referent, .. } = decl.shape else {
                    return None;
                };
                current = referent;
            }
            StructuralPathSegment::Field(field_identity) => {
                let field = find_field_by_identity_in_decl(decl, *field_identity)?;
                current = field.field_type.as_structural()?;
            }
            StructuralPathSegment::Case(_) => {}
            StructuralPathSegment::FixedIndex(_)
            | StructuralPathSegment::RuntimeIndex { .. }
            | StructuralPathSegment::AllElements => match decl.shape {
                StructuralTypeShape::FixedArray { element, .. }
                | StructuralTypeShape::ElementView { element, .. } => current = element,
                StructuralTypeShape::Opaque
                | StructuralTypeShape::BorrowingOpaque { .. }
                | StructuralTypeShape::Reference { .. }
                | StructuralTypeShape::PrimitiveScalar(_)
                | StructuralTypeShape::ByteSequence(_)
                | StructuralTypeShape::Record { .. }
                | StructuralTypeShape::Sum { .. }
                | StructuralTypeShape::Mixed { .. }
                | StructuralTypeShape::TargetSum { .. }
                | StructuralTypeShape::AtomicCell(_)
                | StructuralTypeShape::TypeParameter => return None,
            },
            StructuralPathSegment::FixedRange { .. }
            | StructuralPathSegment::RepresentationView { .. } => return None,
        }
    }
    Some(current)
}

#[allow(clippy::too_many_arguments)]
fn validate_direct_call_secrecy(
    module: &TerminalModule,
    callee: MachineId,
    required_contract: Option<semantic_vocabulary::ContractId>,
    arguments: &[ValueId],
    structural_arguments: &[terminal_psi::StructuralArgument],
    result: Option<ValueDeclaration>,
    secrecy_of: &dyn Fn(ValueId) -> ScalarSecrecy,
    op_id: OperationId,
    violate_op: &dyn Fn(OperationId, &'static str) -> SecretFlowViolation,
) -> SecretFlowResult {
    for arg in structural_arguments {
        for segment in &arg.path {
            if let StructuralPathSegment::RuntimeIndex { index, .. } = segment
                && secrecy_of(*index).is_secret()
            {
                return Err(violate_op(
                    op_id,
                    "secret value cannot be used as a call argument index",
                ));
            }
        }
    }
    if let Some(contract) = module.invocation_machine_contract(callee, required_contract) {
        for (&actual, formal) in arguments.iter().zip(&contract.parameters) {
            if secrecy_of(actual) != formal.secrecy {
                return Err(violate_op(
                    op_id,
                    "call argument secrecy does not match callee parameter",
                ));
            }
        }
        if let (Some(actual), TerminalMachineResult::Scalar(formal)) = (result, &contract.result)
            && actual.secrecy != formal.secrecy
        {
            return Err(violate_op(
                op_id,
                "call result secrecy does not match callee return type",
            ));
        }
    }
    Ok(())
}

fn validate_edge_secrecy(
    blocks_by_id: &HashMap<BlockId, &terminal_psi::Block>,
    target: BlockId,
    arguments: &[ValueId],
    secrecy_of: &dyn Fn(ValueId) -> ScalarSecrecy,
    source_block: BlockId,
    violate_block: &dyn Fn(BlockId, &'static str) -> SecretFlowViolation,
) -> SecretFlowResult {
    if let Some(target_block) = blocks_by_id.get(&target) {
        for (&actual, formal) in arguments.iter().zip(&target_block.parameters) {
            if secrecy_of(actual) != formal.secrecy {
                return Err(violate_block(
                    source_block,
                    "branch or loop edge argument secrecy does not match block parameter",
                ));
            }
        }
    }
    Ok(())
}

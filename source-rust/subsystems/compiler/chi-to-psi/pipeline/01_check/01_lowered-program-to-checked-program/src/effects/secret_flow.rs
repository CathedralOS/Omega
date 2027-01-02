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

use crate::refusal;
use crate::verdict::Roster;
use semantic_vocabulary::{
    BlockId, MachineId, OperationId, PlaceId, ScalarSecrecy, StructuralFieldId, StructuralTypeId,
    ValueId,
};
use std::collections::HashMap;
use terminal_check_tables::program::Elaboration;
use terminal_check_tables::{Checked, Construct, RefusalReason};
use terminal_psi::{
    OperationKind, StructuralAccess, StructuralPathSegment, StructuralTypeDeclaration,
    StructuralTypeShape, TerminalMachine, TerminalMachineResult, TerminalModule, Terminator,
    ValueDeclaration,
};
use terminal_semantics::descriptor_lifetimes::StructuralTypeIndex;
use terminal_semantics::scalar_qualifications::{field_secrecy, primitive_secrecy};

pub(crate) fn validate(elaboration: &Elaboration) -> Checked<()> {
    let module = &elaboration.module;
    let types = StructuralTypeIndex::new(&module.types.structural_types);
    let mut secret_type_cache: HashMap<StructuralTypeId, bool> = HashMap::new();
    for machine in &module.machines {
        validate_machine(elaboration, module, &types, &mut secret_type_cache, machine)?;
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
    elaboration: &Elaboration,
    module: &TerminalModule,
    types: &StructuralTypeIndex<'_>,
    secret_cache: &mut HashMap<StructuralTypeId, bool>,
    machine: &TerminalMachine,
) -> Checked<()> {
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

    let violate_op = |op_id: OperationId, detail: &'static str| {
        Roster::of(elaboration).locate(refusal(
            RefusalReason::Violation,
            machine.id,
            Construct::Operation(op_id),
            detail,
        ))
    };
    let violate_block = |block_id: BlockId, detail: &'static str| {
        Roster::of(elaboration).locate(refusal(
            RefusalReason::Violation,
            machine.id,
            Construct::Block(block_id),
            detail,
        ))
    };

    let secrecy_of = |id: ValueId| -> ScalarSecrecy {
        values
            .get(&id)
            .map_or(ScalarSecrecy::Public, |decl| decl.secrecy)
    };

    let check_public_indices =
        |op_id: OperationId, path: &[StructuralPathSegment]| -> Checked<()> {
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
        |op_id: OperationId, id: ValueId, detail: &'static str| -> Checked<()> {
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
     -> Checked<()> {
        let result = operation.result.structural().ok_or_else(|| {
            violate_op(operation.id, "packed operation lacks its structural result")
        })?;
        let secret_result = contains_secret(module, types, cache, result.structural_type);
        if secret_result {
            use semantic_vocabulary::{
                PackedIntegerBinaryOperation as Binary, PackedIntegerTernaryOperation as Ternary,
                PackedIntegerUnaryOperation as Unary,
            };
            // The destination must protect every lane, including preserved bits.
            let Some(StructuralTypeShape::FixedArray { element, .. }) =
                types.find(result.structural_type).map(|decl| &decl.shape)
            else {
                return Err(violate_op(
                    operation.id,
                    "secret packed result must be a fixed array",
                ));
            };
            let admitted = matches!(
                &operation.kind,
                OperationKind::PackedIntegerUnary {
                    operation: Unary::ShiftRightArithmeticI16x8 { .. }
                        | Unary::ShiftRightArithmeticI32x4 { .. }
                        | Unary::ShiftLeftU32x4 { .. }
                        | Unary::ShiftRightLogicalU32x4 { .. }
                        | Unary::ShiftLeftI16x8 { .. }
                        | Unary::ShiftRightLogicalI16x8 { .. }
                        | Unary::ShiftLeftU64x2 { .. }
                        | Unary::ShiftRightLogicalU64x2 { .. }
                        | Unary::ShiftLeftBytesU8x16 { .. }
                        | Unary::ShiftRightBytesU8x16 { .. }
                        | Unary::ShuffleU32x4 { .. }
                        | Unary::ShiftLeftI32x4 { .. }
                        | Unary::ShiftRightLogicalI32x4 { .. }
                        | Unary::AesMixColumns
                        | Unary::AesInverseMixColumns,
                    ..
                } | OperationKind::PackedIntegerBinary {
                    operation: Binary::WrappingAddI16x8
                        | Binary::WrappingSubI16x8
                        | Binary::WrappingAddU8x16
                        | Binary::WrappingSubU8x16
                        | Binary::WrappingAddU32x4
                        | Binary::WrappingSubU32x4
                        | Binary::WrappingAddI32x4
                        | Binary::WrappingSubI32x4
                        | Binary::WrappingAddU64x2
                        | Binary::WrappingSubU64x2
                        | Binary::BitAndI16x8
                        | Binary::BitAndNotI16x8
                        | Binary::BitXorU64x2
                        | Binary::ClmulStepU64x2
                        | Binary::BitOrU8x16
                        | Binary::BitAndU8x16
                        | Binary::BitAndU32x4
                        | Binary::BitAndNotU32x4
                        | Binary::BitXorU32x4
                        | Binary::BitOrU32x4
                        | Binary::BitAndI32x4
                        | Binary::BitAndNotI32x4
                        | Binary::BitXorI32x4
                        | Binary::BitOrI32x4
                        | Binary::ClmulProductU64x2 { .. }
                        | Binary::AesEncryptRound
                        | Binary::AesEncryptLastRound
                        | Binary::AesDecryptRound
                        | Binary::AesDecryptLastRound
                        | Binary::AesEncryptAfterKey
                        | Binary::AesDecryptAfterKey
                        | Binary::Sha256Message1
                        | Binary::Sha256Message2
                        | Binary::RotateAndExclusiveOr1,
                    ..
                } | OperationKind::PackedIntegerTernary {
                    operation: Ternary::Sha256Rounds2
                        | Ternary::Sha256HashUpper
                        | Ternary::Sha256HashLower
                        | Ternary::Sha256Schedule1
                        | Ternary::ExclusiveOr3
                        | Ternary::BitClearExclusiveOr,
                    ..
                }
            );
            if !admitted || !primitive_secrecy(module, *element).is_secret() {
                return Err(violate_op(
                    operation.id,
                    "unadmitted secret packed operation",
                ));
            }
        }
        for argument in inputs {
            check_public_indices(operation.id, &argument.path)?;
            let root = *place_types.get(&argument.place).ok_or_else(|| {
                violate_op(operation.id, "packed operand has no declared storage type")
            })?;
            // For a range without its own declaration, require the entire
            // underlying storage to be public.
            let projected = resolved_structural_type(types, root, &argument.path).unwrap_or(root);
            if !secret_result
                && (contains_secret(module, types, cache, projected)
                    || path_leaf_secrecy(module, types, root, &argument.path)
                        .is_some_and(|secrecy| secrecy.is_secret()))
            {
                return Err(violate_op(
                    operation.id,
                    "secret packed operand requires secret result lanes",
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
                    let expected = secrecy_of(*condition)
                        .join(secrecy_of(*when_true))
                        .join(secrecy_of(*when_false));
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
                                && terminal_semantics::scalar_qualifications::primitive_qualifications(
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

                // Native addresses, activation claims, atomics, hardware: forbid secret inputs/storage.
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
            Terminator::ReturnUnit { .. }
            | Terminator::ReturnStructural { .. }
            | Terminator::Crash { .. }
            | Terminator::EliminateEmpty { .. }
            | Terminator::InvokeNoNormal { .. }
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
        && terminal_semantics::scalar_qualifications::primitive_qualifications(module, src_elem)
            == terminal_semantics::scalar_qualifications::primitive_qualifications(module, dst_elem)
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
    violate_op: &dyn Fn(OperationId, &'static str) -> terminal_check_tables::Refusal,
) -> Checked<()> {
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
    violate_block: &dyn Fn(BlockId, &'static str) -> terminal_check_tables::Refusal,
) -> Checked<()> {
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

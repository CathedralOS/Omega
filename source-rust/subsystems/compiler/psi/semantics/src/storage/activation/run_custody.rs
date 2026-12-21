// Validates authenticated core boundary contracts for linear `Run` custody operations (empty-run release, split, merge, shared/mutable slice, byte-run init/retire, and zeroed-run init).

use crate::descriptor_lifetimes::StructuralTypeIndex;
use language_core::sealed_intrinsics::{
    ByteRunOperation, RunPartitionOperation, RunSliceOperation,
};
use semantic_vocabulary::{IntegerSign, ScalarType, StructuralFieldId, StructuralTypeId};
use terminal_psi::{
    BoundaryMachineDeclaration, BoundaryMachineResult, BoundaryStructuralResultDeclaration,
    ByteSequenceCarrier, CheckedBoundaryExecution, StructuralAccess, StructuralFieldType,
    StructuralMultiplicity, StructuralTypeDeclaration, StructuralTypeShape, TerminalIdentityIndex,
};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RunDescriptorFields {
    pub run_type: StructuralTypeId, // Outer two-field `(storage: Extent, count: u64)` record.
    pub extent_type: StructuralTypeId, // Inner two-field `(base: address, length: u64)` extent record.
    pub storage: TerminalIdentityIndex,
    pub storage_field: StructuralFieldId,
    pub count: StructuralFieldId,
    pub base: StructuralFieldId,
    pub length: StructuralFieldId,
}

pub struct EmptyRunReleaseContract<'module> {
    pub storage: TerminalIdentityIndex,
    pub count: StructuralFieldId,
    pub length: StructuralFieldId,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub struct RunSplitContract<'module> {
    pub run: RunDescriptorFields,
    pub left: TerminalIdentityIndex,
    pub right: TerminalIdentityIndex,
    pub left_field: StructuralFieldId,
    pub right_field: StructuralFieldId,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub struct RunMergeContract<'module> {
    pub run: RunDescriptorFields,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub struct RunSliceContract<'module> {
    pub run: RunDescriptorFields,
    pub access: StructuralAccess,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub struct ByteRunInitializeContract<'module> {
    pub run: RunDescriptorFields,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub struct ByteRunRetireContract<'module> {
    pub run: RunDescriptorFields,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub fn empty_run_release_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<EmptyRunReleaseContract<'module>, &'static str> {
    if boundary.declaration.as_ref().map(|row| row.execution)
        != Some(CheckedBoundaryExecution::EmptyRunRelease)
        || !boundary.scalar_parameters.is_empty()
    {
        return Err("empty-run release has no authenticated core execution");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("empty-run release requires one owned run");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("empty-run release must return the existing extent");
    };
    if parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("empty-run release changed its linear custody contract");
    }
    let run = run_descriptor(types, parameter.structural_type, "empty-run release")?;
    if run.extent_type != result.structural_type {
        return Err("empty-run release changed its backing or count carrier");
    }
    Ok(EmptyRunReleaseContract {
        storage: run.storage,
        count: run.count,
        length: run.length,
        result,
    })
}

pub fn run_split_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<RunSplitContract<'module>, &'static str> {
    if boundary.declaration.as_ref().map(|row| row.execution)
        != Some(CheckedBoundaryExecution::RunPartition(
            RunPartitionOperation::Split,
        ))
    {
        return Err("run split has no authenticated core execution");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("run split requires one owned run");
    };
    let [cut] = boundary.scalar_parameters.as_slice() else {
        return Err("run split requires one u64 cut");
    };
    if !scalar_is_u64(*cut) {
        return Err("run split cut must be u64");
    }
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("run split must return RunParts");
    };
    if parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("run split changed its linear custody contract");
    }
    let type_index = StructuralTypeIndex::new(types);
    let run = run_descriptor_indexed(&type_index, parameter.structural_type, "run split")?;
    let parts = type_index
        .find(result.structural_type)
        .ok_or("run split lost its RunParts carrier")?;
    let StructuralTypeShape::Record { fields, .. } = &parts.shape else {
        return Err("run split has no RunParts record descriptor");
    };
    let [left, right] = fields.as_slice() else {
        return Err("run split changed its RunParts fields");
    };
    if left.field_type.as_structural() != Some(run.run_type)
        || right.field_type.as_structural() != Some(run.run_type)
        || left.relevance.is_erased()
        || right.relevance.is_erased()
    {
        return Err("run split changed its RunParts element carriers");
    }
    Ok(RunSplitContract {
        run,
        left: left.identity,
        right: right.identity,
        left_field: left.id,
        right_field: right.id,
        result,
    })
}

pub fn run_merge_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<RunMergeContract<'module>, &'static str> {
    if boundary.declaration.as_ref().map(|row| row.execution)
        != Some(CheckedBoundaryExecution::RunPartition(
            RunPartitionOperation::Merge,
        ))
        || !boundary.scalar_parameters.is_empty()
    {
        return Err("run merge has no authenticated core execution");
    }
    let [left, right] = boundary.structural_parameters.as_slice() else {
        return Err("run merge requires two owned runs");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("run merge must return an owned run");
    };
    if left.access != StructuralAccess::Owned
        || right.access != StructuralAccess::Owned
        || left.multiplicity != StructuralMultiplicity::Linear
        || right.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
        || left.structural_type != right.structural_type
        || result.structural_type != left.structural_type
    {
        return Err("run merge changed its linear custody contract");
    }
    let run = run_descriptor(types, left.structural_type, "run merge")?;
    Ok(RunMergeContract { run, result })
}

pub fn run_slice_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<RunSliceContract<'module>, &'static str> {
    let Some(CheckedBoundaryExecution::RunSlice(operation)) =
        boundary.declaration.as_ref().map(|row| row.execution)
    else {
        return Err("run slice has no authenticated core execution");
    };
    if !boundary.scalar_parameters.is_empty() {
        return Err("run slice takes no scalar parameters");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("run slice requires one borrowed run");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("run slice must return a borrowed slice");
    };
    let expected_access = match operation {
        RunSliceOperation::Shared => StructuralAccess::SharedBorrow,
        RunSliceOperation::Mutable => StructuralAccess::MutableBorrow,
    };
    if parameter.access != expected_access {
        return Err("run slice borrow mutability differs from its contract");
    }
    let expected_multiplicity = match operation {
        RunSliceOperation::Shared => StructuralMultiplicity::Unrestricted,
        RunSliceOperation::Mutable => StructuralMultiplicity::Affine,
    };
    if result.multiplicity != expected_multiplicity {
        return Err("run slice result multiplicity differs from its borrow access");
    }
    let type_index = StructuralTypeIndex::new(types);
    let run = run_descriptor_indexed(&type_index, parameter.structural_type, "run slice")?;
    let slice_type = type_index
        .find(result.structural_type)
        .ok_or("run slice lost its result slice descriptor")?;
    let valid_shape = match &slice_type.shape {
        StructuralTypeShape::ElementView { access, .. } => match operation {
            RunSliceOperation::Shared => {
                access.is_none_or(|access| access == StructuralAccess::SharedBorrow)
            }
            RunSliceOperation::Mutable => *access == Some(StructuralAccess::MutableBorrow),
        },
        StructuralTypeShape::ByteSequence(ByteSequenceCarrier::BorrowedView { access }) => {
            match operation {
                RunSliceOperation::Shared => {
                    access.is_none_or(|access| access == StructuralAccess::SharedBorrow)
                }
                RunSliceOperation::Mutable => *access == Some(StructuralAccess::MutableBorrow),
            }
        }
        _ => false,
    };
    if !valid_shape {
        return Err("run slice result must be a borrowed slice view matching its access");
    }
    Ok(RunSliceContract {
        run,
        access: expected_access,
        result,
    })
}

pub fn byte_run_initialize_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<ByteRunInitializeContract<'module>, &'static str> {
    if boundary.declaration.as_ref().map(|row| row.execution)
        != Some(CheckedBoundaryExecution::ByteRun(
            ByteRunOperation::InitializeZeroedBytes,
        ))
        || !boundary.scalar_parameters.is_empty()
    {
        return Err("byte-run initialization has no authenticated core execution");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("byte-run initialization requires one owned extent");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("byte-run initialization must return an owned byte run");
    };
    if parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("byte-run initialization changed its linear custody contract");
    }
    let run = run_descriptor(types, result.structural_type, "byte-run initialization")?;
    if run.extent_type != parameter.structural_type {
        return Err("byte-run initialization changed its backing extent carrier");
    }
    Ok(ByteRunInitializeContract { run, result })
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ZeroedRunInitializeContract<'module> {
    pub run: RunDescriptorFields,
    pub element: StructuralTypeId,
    pub result: &'module BoundaryStructuralResultDeclaration,
}

pub fn zeroed_run_initialize_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<ZeroedRunInitializeContract<'module>, &'static str> {
    let Some(CheckedBoundaryExecution::ZeroedRun { element }) =
        boundary.declaration.as_ref().map(|row| row.execution)
    else {
        return Err("zeroed-run initialization has no authenticated core execution");
    };
    if !boundary.scalar_parameters.is_empty() {
        return Err("zeroed-run initialization takes no scalar parameters");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("zeroed-run initialization requires one owned extent");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("zeroed-run initialization must return an owned run");
    };
    if parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("zeroed-run initialization changed its linear custody contract");
    }
    let type_index = StructuralTypeIndex::new(types);
    let run = run_descriptor_indexed(
        &type_index,
        result.structural_type,
        "zeroed-run initialization",
    )?;
    if run.extent_type != parameter.structural_type {
        return Err("zeroed-run initialization changed its backing extent carrier");
    }
    validate_zero_initializable_type_indexed(&type_index, element)?;
    Ok(ZeroedRunInitializeContract {
        run,
        element,
        result,
    })
}

#[cfg(test)]
fn validate_zero_initializable_type(
    types: &[StructuralTypeDeclaration],
    element: StructuralTypeId,
) -> Result<(), &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    validate_zero_initializable_type_indexed(&type_index, element)
}

fn validate_zero_initializable_type_indexed(
    type_index: &StructuralTypeIndex<'_>,
    element: StructuralTypeId,
) -> Result<(), &'static str> {
    fn visit_scalar(scalar: ScalarType) -> Result<(), &'static str> {
        match scalar {
            ScalarType::Integer(integer) if integer.bits().is_some() => Ok(()),
            ScalarType::Boolean | ScalarType::IeeeFloat(_) => Ok(()),
            _ => Err("zeroed-run element contains a non-zero-initializable scalar"),
        }
    }
    #[derive(Clone, Copy)]
    enum Visit {
        New,
        Active,
        Verified,
    }
    enum Frame<'a> {
        Enter(StructuralTypeId),
        Fields(usize, &'a [terminal_psi::StructuralFieldDeclaration]),
    }

    // Each active composite retains only its unvisited field suffix. A fixed
    // array resumes with an empty suffix after its element has been checked.
    let mut visits = vec![Visit::New; type_index.len()];
    let mut stack = vec![Frame::Enter(element)];
    while let Some(frame) = stack.pop() {
        let identity = match frame {
            Frame::Enter(id) => id,
            Frame::Fields(slot, fields) => {
                let Some((field, tail)) = fields.split_first() else {
                    visits[slot] = Visit::Verified;
                    continue;
                };
                if field.relevance.is_erased() {
                    return Err(
                        "zeroed-run element cannot synthesize erased fields from zero bytes",
                    );
                }
                stack.push(Frame::Fields(slot, tail));
                match &field.field_type {
                    StructuralFieldType::Scalar(scalar) => visit_scalar(*scalar)?,
                    StructuralFieldType::Atomic(scalar) => {
                        if semantic_vocabulary::AtomicCellType::from_scalar(*scalar).is_none() {
                            return Err("zeroed-run element contains an unsupported atomic field");
                        }
                        visit_scalar(*scalar)?;
                    }
                    StructuralFieldType::IeeeFloat(_) => {}
                    StructuralFieldType::Structural(child) => stack.push(Frame::Enter(*child)),
                    _ => return Err("zeroed-run element contains a non-zero-initializable field"),
                }
                continue;
            }
        };
        let slot = type_index
            .unique_position(identity)
            .ok_or("zeroed-run element lost its structural declaration")?;
        match visits[slot] {
            Visit::Verified => continue,
            Visit::Active => return Err("zeroed-run element cannot contain cyclic inline storage"),
            Visit::New => visits[slot] = Visit::Active,
        }
        let declaration = &type_index.types()[slot];
        if declaration.multiplicity == StructuralMultiplicity::Linear
            || declaration.owns_linear_claim
            || declaration.nominal_cleanup.is_some()
            || !declaration.no_code_affine_cleanup
            || declaration.has_erased_lifetimes
            || !declaration.requires.is_empty()
            || declaration.quotient_carrier.is_some()
            || declaration.scalar_restriction.is_some()
        {
            return Err("zeroed-run element must be plain, non-linear, and unrestricted");
        }
        match &declaration.shape {
            StructuralTypeShape::PrimitiveScalar(scalar) => visit_scalar(*scalar)?,
            StructuralTypeShape::AtomicCell(cell)
                if cell.is_supported()
                    && !matches!(cell, semantic_vocabulary::AtomicCellType::BoundedInteger(_)) =>
            {
                visit_scalar(cell.scalar_type())?;
            }
            StructuralTypeShape::FixedArray { element, .. } => {
                stack.push(Frame::Fields(slot, &[]));
                stack.push(Frame::Enter(*element));
                continue;
            }
            StructuralTypeShape::Record {
                storage:
                    terminal_psi::StructuralRecordStorage::AccessView(_)
                    | terminal_psi::StructuralRecordStorage::Accessor(_),
                ..
            } => return Err("zeroed-run element cannot be an access view or accessor record"),
            StructuralTypeShape::Record { fields, .. } => {
                stack.push(Frame::Fields(slot, fields));
                continue;
            }
            StructuralTypeShape::Sum { cases, .. } => {
                // Only the first variant has the all-zero tag.
                let first = cases
                    .first()
                    .ok_or("zeroed-run sum element has no initial zero-tag variant")?;
                stack.push(Frame::Fields(slot, &first.fields));
                continue;
            }
            _ => return Err("zeroed-run element type cannot be zero-initialized"),
        }
        visits[slot] = Visit::Verified;
    }
    Ok(())
}

pub fn byte_run_retire_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<ByteRunRetireContract<'module>, &'static str> {
    if !matches!(
        boundary.declaration.as_ref().map(|row| row.execution),
        Some(CheckedBoundaryExecution::ByteRun(
            ByteRunOperation::RetireByteRun | ByteRunOperation::RetirePlainRun,
        ))
    ) || !boundary.scalar_parameters.is_empty()
    {
        return Err("byte-run retirement has no authenticated core execution");
    }
    let [parameter] = boundary.structural_parameters.as_slice() else {
        return Err("byte-run retirement requires one owned byte run");
    };
    let BoundaryMachineResult::Structural(result) = &boundary.result else {
        return Err("byte-run retirement must return the existing extent");
    };
    if parameter.access != StructuralAccess::Owned
        || parameter.multiplicity != StructuralMultiplicity::Linear
        || result.multiplicity != StructuralMultiplicity::Linear
    {
        return Err("byte-run retirement changed its linear custody contract");
    }
    let run = run_descriptor(types, parameter.structural_type, "byte-run retirement")?;
    if run.extent_type != result.structural_type {
        return Err("byte-run retirement changed its backing extent carrier");
    }
    Ok(ByteRunRetireContract { run, result })
}

fn run_descriptor(
    types: &[StructuralTypeDeclaration],
    run_type: StructuralTypeId,
    operation: &'static str,
) -> Result<RunDescriptorFields, &'static str> {
    let type_index = StructuralTypeIndex::new(types);
    run_descriptor_indexed(&type_index, run_type, operation)
}

fn run_descriptor_indexed(
    type_index: &StructuralTypeIndex<'_>,
    run_type: StructuralTypeId,
    _operation: &'static str,
) -> Result<RunDescriptorFields, &'static str> {
    let run = type_index
        .find(run_type)
        .ok_or("run custody operation lost its run carrier")?;
    let StructuralTypeShape::Record { fields, .. } = &run.shape else {
        return Err("run custody operation has no record descriptor");
    };
    let [storage, count] = fields.as_slice() else {
        return Err("run custody operation changed its descriptor fields");
    };
    let Some(extent_type) = storage.field_type.as_structural() else {
        return Err("run custody operation changed its backing carrier");
    };
    if storage.relevance.is_erased()
        || count.relevance.is_erased()
        || !unsigned_count(&count.field_type)
    {
        return Err("run custody operation changed its backing or count carrier");
    }
    let extent = type_index
        .find(extent_type)
        .ok_or("run custody operation lost its extent carrier")?;
    let StructuralTypeShape::Record { fields, .. } = &extent.shape else {
        return Err("run custody operation has no extent descriptor");
    };
    let [base, length] = fields.as_slice() else {
        return Err("run custody operation changed its extent fields");
    };
    if base.relevance.is_erased()
        || !address_scalar(&base.field_type)
        || length.relevance.is_erased()
        || !unsigned_count(&length.field_type)
    {
        return Err("run custody operation changed its extent base or length carrier");
    }
    Ok(RunDescriptorFields {
        run_type,
        extent_type,
        storage: storage.identity,
        storage_field: storage.id,
        count: count.id,
        base: base.id,
        length: length.id,
    })
}

fn scalar_is_u64(scalar: ScalarType) -> bool {
    scalar.as_integer().is_some_and(|integer| {
        integer.is_computational()
            && integer.sign() == IntegerSign::Unsigned
            && integer.bits() == Some(64)
    })
}

fn unsigned_count(field: &StructuralFieldType) -> bool {
    field.scalar_type().is_some_and(scalar_is_u64)
}

fn address_scalar(field: &StructuralFieldType) -> bool {
    field
        .scalar_type()
        .and_then(|scalar| scalar.as_integer())
        .is_some_and(|integer| integer.is_address())
}

#[cfg(test)]
mod tests {
    use super::*;
    use language_core::BindingRelevance;
    use semantic_vocabulary::{CallableContractId, IeeeFloatFormat};
    use terminal_psi::{ArrayExtent, StructuralFieldDeclaration, StructuralRecordStorage};

    fn field(
        id: u64,
        relevance: BindingRelevance,
        field_type: StructuralFieldType,
    ) -> StructuralFieldDeclaration {
        StructuralFieldDeclaration {
            declaration_identity: Default::default(),
            id: StructuralFieldId::new(id).unwrap(),
            identity: TerminalIdentityIndex(id as u32),
            inline_carrier: None,
            relevance,
            storage: None,
            field_type,
        }
    }

    #[test]
    fn run_extent_distinguishes_addresses_from_equal_width_counts() {
        use BindingRelevance::Relevant;
        use semantic_vocabulary::IntegerType;

        let run_type = StructuralTypeId::new(1).unwrap();
        let extent_type = StructuralTypeId::new(2).unwrap();
        let scalar = |integer| StructuralFieldType::Scalar(ScalarType::Integer(integer));
        let check = |base, length, count| {
            let types = [
                plain_type(
                    1,
                    StructuralTypeShape::Record {
                        storage: StructuralRecordStorage::Packed,
                        fields: vec![
                            field(1, Relevant, StructuralFieldType::Structural(extent_type)),
                            field(2, Relevant, scalar(count)),
                        ],
                    },
                ),
                plain_type(
                    2,
                    StructuralTypeShape::Record {
                        storage: StructuralRecordStorage::Packed,
                        fields: vec![
                            field(3, Relevant, scalar(base)),
                            field(4, Relevant, scalar(length)),
                        ],
                    },
                ),
            ];
            run_descriptor(&types, run_type, "run slice")
        };
        let count = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        assert!(check(count, count, count).is_err());
        for bits in [32, 64] {
            let base = IntegerType::address(bits).unwrap();
            check(base, count, count).unwrap();
            assert!(check(base, base, count).is_err());
            assert!(check(base, count, base).is_err());
        }
    }

    fn plain_type(raw: u64, shape: StructuralTypeShape) -> StructuralTypeDeclaration {
        StructuralTypeDeclaration {
            declaration_identity: Default::default(),
            id: StructuralTypeId::new(raw).unwrap(),
            identity: TerminalIdentityIndex(raw as u32),
            owns_linear_claim: false,
            multiplicity: StructuralMultiplicity::Affine,
            no_code_affine_cleanup: true,
            descriptor_cleanup: true,
            has_erased_lifetimes: false,
            nominal_cleanup: None,
            quotient_carrier: None,
            scalar_restriction: None,
            requires: Vec::new(),
            shape,
        }
    }

    #[test]
    fn zero_initializable_checks_deep_storage_without_recursion() {
        let root = StructuralTypeId::new(1).unwrap();
        let mut types: Vec<_> = (1..=16_384)
            .map(|id| {
                plain_type(
                    id,
                    StructuralTypeShape::FixedArray {
                        element: StructuralTypeId::new(id + 1).unwrap(),
                        length: ArrayExtent::Literal(1),
                    },
                )
            })
            .collect();
        types.push(plain_type(
            16_385,
            StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean),
        ));
        assert_eq!(validate_zero_initializable_type(&types, root), Ok(()));
        types.last_mut().unwrap().shape = StructuralTypeShape::FixedArray {
            element: root,
            length: ArrayExtent::Literal(1),
        };
        assert_eq!(
            validate_zero_initializable_type(&types, root),
            Err("zeroed-run element cannot contain cyclic inline storage")
        );
        types.pop();
        assert_eq!(
            validate_zero_initializable_type(&types, root),
            Err("zeroed-run element lost its structural declaration")
        );
    }

    #[test]
    fn zero_initializable_rejects_ambiguous_storage() {
        let root = StructuralTypeId::new(1).unwrap();
        let types = [
            plain_type(1, StructuralTypeShape::PrimitiveScalar(ScalarType::Boolean)),
            plain_type(
                1,
                StructuralTypeShape::FixedArray {
                    element: root,
                    length: ArrayExtent::Literal(1),
                },
            ),
        ];
        assert!(validate_zero_initializable_type(&types, root).is_err());
    }

    #[test]
    fn zero_initializable_accepts_ieee_float_scalars_and_fixed_arrays() {
        let f32_id = StructuralTypeId::new(1).unwrap();
        let f64_id = StructuralTypeId::new(2).unwrap();
        let f32_array_id = StructuralTypeId::new(3).unwrap();
        let f64_array_id = StructuralTypeId::new(4).unwrap();
        let types = vec![
            plain_type(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::IeeeFloat(
                    IeeeFloatFormat::Binary32,
                )),
            ),
            plain_type(
                2,
                StructuralTypeShape::PrimitiveScalar(ScalarType::IeeeFloat(
                    IeeeFloatFormat::Binary64,
                )),
            ),
            plain_type(
                3,
                StructuralTypeShape::FixedArray {
                    element: f32_id,
                    length: ArrayExtent::Literal(64),
                },
            ),
            plain_type(
                4,
                StructuralTypeShape::FixedArray {
                    element: f64_id,
                    length: ArrayExtent::Literal(8),
                },
            ),
        ];

        assert_eq!(validate_zero_initializable_type(&types, f32_id), Ok(()));
        assert_eq!(validate_zero_initializable_type(&types, f64_id), Ok(()));
        assert_eq!(
            validate_zero_initializable_type(&types, f32_array_id),
            Ok(())
        );
        assert_eq!(
            validate_zero_initializable_type(&types, f64_array_id),
            Ok(())
        );
    }

    #[test]
    fn zero_initializable_rejects_callable_scalars_and_fixed_arrays() {
        let callable_id = StructuralTypeId::new(1).unwrap();
        let callable_array_id = StructuralTypeId::new(2).unwrap();
        let contract = CallableContractId::new(1).unwrap();
        let types = vec![
            plain_type(
                1,
                StructuralTypeShape::PrimitiveScalar(ScalarType::Callable(contract)),
            ),
            plain_type(
                2,
                StructuralTypeShape::FixedArray {
                    element: callable_id,
                    length: ArrayExtent::Literal(4),
                },
            ),
        ];

        assert!(validate_zero_initializable_type(&types, callable_id).is_err());
        assert!(validate_zero_initializable_type(&types, callable_array_id).is_err());
    }

    #[test]
    fn zero_initializable_rejects_access_views_erased_fields_unbounded_ints_and_unsupported_atomics()
     {
        use semantic_vocabulary::{
            AtomicCellType, AuthoredRecordStorage, IntegerType, StructuralCaseId,
        };
        use terminal_psi::StructuralCaseDeclaration;

        let u32_type = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i128_type = IntegerType::new(IntegerSign::Signed, 128).unwrap();
        let u32_scalar = ScalarType::Integer(u32_type);
        let unbounded_scalar = ScalarType::Integer(IntegerType::unbounded(IntegerSign::Unsigned));
        let f64_scalar = ScalarType::IeeeFloat(IeeeFloatFormat::Binary64);
        let geometry = AuthoredRecordStorage {
            byte_size: 4,
            byte_alignment: 4,
        };

        let types = vec![
            plain_type(
                1,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![field(
                        1,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Atomic(u32_scalar),
                    )],
                },
            ),
            plain_type(
                2,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::AccessView(geometry),
                    fields: vec![field(
                        2,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(u32_scalar),
                    )],
                },
            ),
            plain_type(
                3,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![field(
                        3,
                        BindingRelevance::Erased,
                        StructuralFieldType::Scalar(u32_scalar),
                    )],
                },
            ),
            plain_type(
                4,
                StructuralTypeShape::Sum {
                    cases: vec![StructuralCaseDeclaration {
                        declaration_identity: Default::default(),
                        id: StructuralCaseId::new(1).unwrap(),
                        identity: TerminalIdentityIndex(1),
                        fields: vec![field(
                            4,
                            BindingRelevance::Erased,
                            StructuralFieldType::Scalar(u32_scalar),
                        )],
                    }],
                },
            ),
            plain_type(5, StructuralTypeShape::PrimitiveScalar(unbounded_scalar)),
            plain_type(
                6,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Packed,
                    fields: vec![field(
                        6,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Atomic(f64_scalar),
                    )],
                },
            ),
            plain_type(
                7,
                StructuralTypeShape::AtomicCell(AtomicCellType::Integer(i128_type)),
            ),
            plain_type(
                8,
                StructuralTypeShape::AtomicCell(AtomicCellType::Integer(u32_type)),
            ),
            plain_type(
                9,
                StructuralTypeShape::Record {
                    storage: StructuralRecordStorage::Accessor(geometry),
                    fields: vec![field(
                        9,
                        BindingRelevance::Relevant,
                        StructuralFieldType::Scalar(u32_scalar),
                    )],
                },
            ),
        ];

        let id = |raw| StructuralTypeId::new(raw).unwrap();
        assert_eq!(validate_zero_initializable_type(&types, id(1)), Ok(()));
        assert_eq!(validate_zero_initializable_type(&types, id(8)), Ok(()));
        for bad in [2, 3, 4, 5, 6, 7, 9] {
            assert!(
                validate_zero_initializable_type(&types, id(bad)).is_err(),
                "expected type {bad} to be rejected for zeroed-run initialization"
            );
        }
    }
}

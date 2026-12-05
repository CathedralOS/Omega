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
    pub run_type: StructuralTypeId,
    pub extent_type: StructuralTypeId,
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
    let run = run_descriptor(types, parameter.structural_type, "run split")?;
    let parts = terminal_psi::find_structural_type(types, result.structural_type)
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
    let run = run_descriptor(types, parameter.structural_type, "run slice")?;
    let slice_type = terminal_psi::find_structural_type(types, result.structural_type)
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

pub fn byte_run_retire_contract<'module>(
    types: &'module [StructuralTypeDeclaration],
    boundary: &'module BoundaryMachineDeclaration,
) -> Result<ByteRunRetireContract<'module>, &'static str> {
    if boundary.declaration.as_ref().map(|row| row.execution)
        != Some(CheckedBoundaryExecution::ByteRun(
            ByteRunOperation::RetireByteRun,
        ))
        || !boundary.scalar_parameters.is_empty()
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
    _operation: &'static str,
) -> Result<RunDescriptorFields, &'static str> {
    let run = terminal_psi::find_structural_type(types, run_type)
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
    let extent = terminal_psi::find_structural_type(types, extent_type)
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
        integer.sign() == IntegerSign::Unsigned && integer.bits() == Some(64)
    })
}

fn unsigned_count(field: &StructuralFieldType) -> bool {
    field.scalar_type().is_some_and(scalar_is_u64)
}

fn address_scalar(field: &StructuralFieldType) -> bool {
    field
        .scalar_type()
        .and_then(|scalar| scalar.as_integer())
        .is_some_and(|integer| integer.bits() == Some(64))
}

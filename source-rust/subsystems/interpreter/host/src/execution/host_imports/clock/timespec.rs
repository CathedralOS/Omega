// Reads and writes 16-byte Darwin/Linux `timespec` values over authenticated,
// 8-byte-aligned borrowed storage for `clock_gettime` and `nanosleep`.

use std::sync::{Arc, Mutex};

use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{BoundaryMachineId, IntegerValue};
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffect, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportSignature, TerminalScalarValue,
};
use terminal_psi::{StructuralAccess, StructuralMultiplicity};

use super::super::borrowed_storage::{CapturedStorage, StorageTransfer};
use super::{ClockImplementation, ClockNamespace, TerminalClockEnvironment, TerminalRuntimeError};

pub(super) fn admit(
    signature: &TerminalImportSignature,
    layouts: &[NativeBorrowedStorageLayout],
    implementation: ClockImplementation,
) -> Result<NativeBorrowedStorageLayout, TerminalRuntimeError> {
    let invalid = super::super::unprovisioned(
        "clock timespec requires an admitted loan covering aligned native storage",
    );
    let [parameter] = signature.structural_parameters.as_slice() else {
        return Err(invalid());
    };
    let layout = layouts
        .iter()
        .find(|layout| layout.structural_type == parameter.structural_type)
        .ok_or_else(invalid)?;
    let access_valid = match implementation {
        ClockImplementation::ReadTimespec => parameter.access == StructuralAccess::MutableBorrow,
        ClockImplementation::Nanosleep => matches!(
            parameter.access,
            terminal_psi::reading_borrow_pair_pattern!()
        ),
        ClockImplementation::Read
        | ClockImplementation::Poll
        | ClockImplementation::WindowsWord(_)
        | ClockImplementation::WindowsSleep => false,
    };
    if !access_valid
        || parameter.multiplicity != StructuralMultiplicity::Unrestricted
        || !parameter.qualifications.is_empty()
        || !parameter.projected_qualifications.is_empty()
        || layout.byte_size < 16
        || layout.alignment < 8
    {
        return Err(invalid());
    }
    Ok(layout.clone())
}

pub(super) fn read(
    effect: &TerminalEffect,
    buffers: &mut [TerminalBoundaryStorageBuffer],
    boundary: BoundaryMachineId,
    signature: &TerminalImportSignature,
    layout: &NativeBorrowedStorageLayout,
    clock: &Arc<Mutex<TerminalClockEnvironment>>,
    namespace: ClockNamespace,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let invalid =
        super::super::refusal("clock timespec operands differ from the installed contract");
    let call = super::super::call_operands(effect, invalid)?;
    let selector = super::selector(call.arguments, signature)?;
    if *call.boundary != boundary
        || *call.result != signature.result
        || call.structural_arguments.len() != 1
        || call.structural_arguments[0].structural_type != layout.structural_type
        || !matches!(call.byte_sequence_arguments, [None])
    {
        return Err(invalid());
    }
    let mut storage = CapturedStorage::capture(
        0,
        buffers,
        StructuralAccess::MutableBorrow,
        Some(layout),
        16,
        StorageTransfer::ReplacePrefix,
    )?;
    let reading = clock
        .lock()
        .map_err(|_| TerminalEffectRejection::new("clock snapshot lock is poisoned"))?
        .reading(namespace, selector)?;
    let seconds = i64::try_from(reading / 1_000_000_000).map_err(|_| invalid())?;
    let nanoseconds = i64::try_from(reading % 1_000_000_000).map_err(|_| invalid())?;
    let result = super::status_result(signature, 0)?;
    storage
        .bytes
        .get_mut(..8)
        .ok_or_else(invalid)?
        .copy_from_slice(&seconds.to_le_bytes());
    storage
        .bytes
        .get_mut(8..16)
        .ok_or_else(invalid)?
        .copy_from_slice(&nanoseconds.to_le_bytes());
    storage.stage(buffers, 16)?;
    Ok(result)
}

pub(super) fn sleep(
    effect: &TerminalEffect,
    buffers: &[TerminalBoundaryStorageBuffer],
    boundary: BoundaryMachineId,
    signature: &TerminalImportSignature,
    layout: &NativeBorrowedStorageLayout,
    clock: &Arc<Mutex<TerminalClockEnvironment>>,
    namespace: ClockNamespace,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let invalid = super::super::refusal("nanosleep operands differ from the installed contract");
    let call = super::super::call_operands(effect, invalid)?;
    let [
        TerminalScalarValue::Integer {
            scalar_type,
            value: IntegerValue::Unsigned(remainder),
        },
    ] = call.arguments
    else {
        return Err(invalid());
    };
    if *call.boundary != boundary
        || *call.result != signature.result
        || signature.scalar_parameters.as_slice()
            != [semantic_vocabulary::ScalarType::Integer(*scalar_type)]
        || !scalar_type.admits(IntegerValue::Unsigned(*remainder))
        || call.structural_arguments.len() != 1
        || call.structural_arguments[0].structural_type != layout.structural_type
        || !matches!(call.byte_sequence_arguments, [None])
    {
        return Err(invalid());
    }
    if *remainder != 0 {
        return Err(TerminalEffectRejection::new(
            "nanosleep does not admit a non-null remainder pointer",
        ));
    }
    let parameter = signature
        .structural_parameters
        .first()
        .ok_or_else(invalid)?;
    let storage = CapturedStorage::capture(
        0,
        buffers,
        parameter.access,
        Some(layout),
        16,
        StorageTransfer::Observe,
    )?;
    let seconds = i64::from_le_bytes(
        storage
            .bytes
            .get(..8)
            .ok_or_else(invalid)?
            .try_into()
            .map_err(|_| invalid())?,
    );
    let nanoseconds = i64::from_le_bytes(
        storage
            .bytes
            .get(8..16)
            .ok_or_else(invalid)?
            .try_into()
            .map_err(|_| invalid())?,
    );
    if seconds < 0 || !(0..1_000_000_000).contains(&nanoseconds) {
        if matches!(namespace, ClockNamespace::Darwin) {
            return Err(TerminalEffectRejection::new(
                "Darwin nanosleep error requires a hosted errno model",
            ));
        }
        // Linux returns raw -EINVAL (-22) directly from the syscall; Darwin
        // reports errors via libc errno, which has no hosted model here.
        return super::status_result(signature, -22);
    }
    let duration = u64::try_from(seconds)
        .ok()
        .and_then(|seconds| seconds.checked_mul(1_000_000_000))
        .and_then(|seconds| {
            u64::try_from(nanoseconds)
                .ok()
                .and_then(|nanoseconds| seconds.checked_add(nanoseconds))
        })
        .ok_or_else(|| {
            TerminalEffectRejection::new("nanosleep duration exceeds modeled nanoseconds")
        })?;
    super::wait(clock, signature, duration)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::TerminalClockSnapshot;
    use semantic_vocabulary::{
        BlockId, IntegerSign, IntegerType, MachineId, OperationId, ScalarType, StructuralTypeId,
    };
    use terminal_interpreter::{
        TerminalEffectWait, TerminalImportStructuralParameter, TerminalStructuralValue,
    };
    use terminal_psi::{
        BoundaryCompletion, BoundaryMachineResult, SemanticFingerprint, TerminalModule,
        TerminalPsiIdentity,
    };

    #[test]
    fn nanosleep_rejects_non_null_remainder_pointer() {
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let req_type = StructuralTypeId::new(1).unwrap();
        let result = BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into());
        let signature = TerminalImportSignature {
            completion: BoundaryCompletion::NormalReturn,
            scalar_parameters: vec![ScalarType::Integer(u64_t)],
            structural_parameters: vec![TerminalImportStructuralParameter {
                structural_type: req_type,
                access: StructuralAccess::SharedBorrow,
                multiplicity: StructuralMultiplicity::Unrestricted,
                qualifications: Vec::new(),
                projected_qualifications: Vec::new(),
            }],
            result: result.clone(),
            result_reference_regions: Vec::new(),
            result_lifetimes: None,
            normal_qualifications: Vec::new(),
        };
        let layout = NativeBorrowedStorageLayout::new(req_type, 16, 8, [], [], []);
        let clock = Arc::new(Mutex::new(TerminalClockEnvironment::Snapshot(
            TerminalClockSnapshot {
                monotonic_nanoseconds: 0,
                unix_nanoseconds: 0,
            },
        )));
        let effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: TerminalEffectWait {
                program: terminal_codec::TerminalExecutionIdentity::portable(TerminalPsiIdentity {
                    vocabulary_marker: TerminalModule::for_entry(MachineId::new(1).unwrap())
                        .vocabulary_marker,
                    program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                }),
                machine: MachineId::new(1).unwrap(),
                block: BlockId::new(1).unwrap(),
                operation: OperationId::new(1).unwrap(),
                boundary,
            },
            arguments: vec![TerminalScalarValue::Integer {
                scalar_type: u64_t,
                value: IntegerValue::Unsigned(0x1000),
            }],
            structural_arguments: vec![TerminalStructuralValue::minted(1, req_type, Vec::new())],
            byte_sequence_arguments: vec![None],
            completion_receipts: Vec::new(),
            result,
        };
        let error = sleep(
            &effect,
            &[],
            boundary,
            &signature,
            &layout,
            &clock,
            ClockNamespace::Linux,
        )
        .unwrap_err();
        assert!(
            format!("{error:?}").contains("non-null remainder pointer"),
            "unexpected rejection: {error:?}"
        );
    }
}

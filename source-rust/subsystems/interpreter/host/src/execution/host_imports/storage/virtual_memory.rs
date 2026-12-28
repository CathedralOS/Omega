// We adapt Linux/Darwin `mmap`/`munmap` and Windows `VirtualAlloc`/`VirtualFree`
// imports onto the host's tracked `AllocationValues` ledger.

use std::sync::{Arc, Mutex};

use calling_conventions::{CallSignature, ValueShape};
use semantic_vocabulary::{BoundaryMachineId, IntegerSign, IntegerType, IntegerValue, ScalarType};
use target::TargetProfile;
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryParameterKind};

use super::super::{TerminalRuntimeError, admit_exact_foreign_call, call_operands, refusal};
use super::allocation::AllocationValues;

#[derive(Clone, Copy)]
enum VirtualMemoryOperation {
    LinuxMmap,
    LinuxMunmap,
    LinuxMadvise,
    DarwinMmap,
    DarwinMunmap,
    WindowsVirtualAlloc,
    WindowsVirtualFree,
}

#[derive(Clone)]
pub(in crate::execution::host_imports) struct VirtualMemoryImport {
    boundary: BoundaryMachineId,
    signature: TerminalImportSignature,
    operation: VirtualMemoryOperation,
    values: Arc<Mutex<AllocationValues>>, // Shared with heap/Wasm allocators so page maps count against the same budget.
}

impl VirtualMemoryImport {
    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        values: Arc<Mutex<AllocationValues>>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some(operation) = select_operation(binding)? else {
            return Ok(None);
        };
        let signature = TerminalImportSignature::from(declaration);
        validate_signature(&signature, declaration, binding, operation)?;
        let _ = program;
        Ok(Some(Self {
            boundary: declaration.id,
            signature,
            operation,
            values,
        }))
    }
}

// @Volatile: syscall numbers must stay in sync with Linux x86_64/arm64 ABI tables.
fn select_operation(
    binding: &NormalizedForeignCallBinding,
) -> Result<Option<VirtualMemoryOperation>, TerminalRuntimeError> {
    if let Some(system_call) = binding.system_call() {
        return Ok(match (system_call.target, system_call.number) {
            (TargetProfile::LinuxX64, 9) | (TargetProfile::LinuxArm64, 222) => {
                Some(VirtualMemoryOperation::LinuxMmap)
            }
            (TargetProfile::LinuxX64, 11) | (TargetProfile::LinuxArm64, 215) => {
                Some(VirtualMemoryOperation::LinuxMunmap)
            }
            (TargetProfile::LinuxX64, 28) | (TargetProfile::LinuxArm64, 233) => {
                Some(VirtualMemoryOperation::LinuxMadvise)
            }
            _ => None,
        });
    }
    let Some(locator) = binding.foreign_import_locator() else {
        return Ok(None);
    };
    let target = locator.target();
    if target.imports_through_pe() {
        let target::ForeignLocatorCandidate::PeByName { library, export } = locator.locator()
        else {
            return Ok(None);
        };
        if library.as_slice() != b"kernel32.dll" {
            return Ok(None);
        }
        return Ok(match export.as_slice() {
            b"VirtualAlloc" => Some(VirtualMemoryOperation::WindowsVirtualAlloc),
            b"VirtualFree" => Some(VirtualMemoryOperation::WindowsVirtualFree),
            _ => None,
        });
    }
    if matches!(target, TargetProfile::MacosArm64 | TargetProfile::MacosX64) {
        let target::ForeignLocatorCandidate::MachODylibSymbol {
            install_name,
            symbol,
        } = locator.locator()
        else {
            return Ok(None);
        };
        if install_name.as_slice() != b"/usr/lib/libSystem.B.dylib" {
            return Ok(None);
        }
        return Ok(match symbol.as_slice() {
            b"_mmap" => Some(VirtualMemoryOperation::DarwinMmap),
            b"_munmap" => Some(VirtualMemoryOperation::DarwinMunmap),
            _ => None,
        });
    }
    Ok(None)
}

fn int_type(sign: IntegerSign, bits: u16) -> Result<ScalarType, TerminalRuntimeError> {
    Ok(ScalarType::Integer(IntegerType::new(sign, bits).map_err(
        |_| TerminalRuntimeError::InvalidProvision("unsupported integer type"),
    )?))
}

fn validate_signature(
    signature: &TerminalImportSignature,
    declaration: &BoundaryMachineDeclaration,
    binding: &NormalizedForeignCallBinding,
    operation: VirtualMemoryOperation,
) -> Result<(), TerminalRuntimeError> {
    let u64_t = int_type(IntegerSign::Unsigned, 64)?;
    let i64_t = int_type(IntegerSign::Signed, 64)?;
    let u32_t = int_type(IntegerSign::Unsigned, 32)?;
    let i32_t = int_type(IntegerSign::Signed, 32)?;

    let expected_parameters: &[ScalarType] = match operation {
        VirtualMemoryOperation::LinuxMmap => &[u64_t, u64_t, u64_t, u64_t, i64_t, u64_t],
        VirtualMemoryOperation::LinuxMadvise => &[u64_t, u64_t, i32_t],
        VirtualMemoryOperation::LinuxMunmap => &[u64_t, u64_t],
        VirtualMemoryOperation::DarwinMmap => &[u64_t, u64_t, i32_t, i32_t, i32_t, i64_t],
        VirtualMemoryOperation::DarwinMunmap => &[u64_t, u64_t],
        VirtualMemoryOperation::WindowsVirtualAlloc => &[u64_t, u64_t, u32_t, u32_t],
        VirtualMemoryOperation::WindowsVirtualFree => &[u64_t, u64_t, u32_t],
    };
    let expected_result = match operation {
        VirtualMemoryOperation::LinuxMmap
        | VirtualMemoryOperation::LinuxMunmap
        | VirtualMemoryOperation::LinuxMadvise => i64_t,
        VirtualMemoryOperation::DarwinMmap | VirtualMemoryOperation::WindowsVirtualAlloc => u64_t,
        VirtualMemoryOperation::DarwinMunmap | VirtualMemoryOperation::WindowsVirtualFree => i32_t,
    };

    if signature.scalar_parameters.as_slice() != expected_parameters
        || !signature.structural_parameters.is_empty()
        || declaration.parameter_order.len() != expected_parameters.len()
        || declaration
            .parameter_order
            .iter()
            .any(|kind| *kind != BoundaryParameterKind::Scalar)
        || signature.result != terminal_psi::BoundaryMachineResult::Scalar(expected_result.into())
    {
        return Err(TerminalRuntimeError::InvalidProvision(
            "virtual-memory import signature differs from OS ABI contract",
        ));
    }

    let native_signature = match operation {
        VirtualMemoryOperation::LinuxMmap => CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 6],
            result: Some(ValueShape::integer(8, 8)),
        },
        VirtualMemoryOperation::LinuxMadvise => CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(4, 4),
            ],
            result: Some(ValueShape::integer(8, 8)),
        },
        VirtualMemoryOperation::LinuxMunmap => CallSignature {
            parameters: vec![ValueShape::integer(8, 8); 2],
            result: Some(ValueShape::integer(8, 8)),
        },
        VirtualMemoryOperation::DarwinMmap => CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(4, 4),
                ValueShape::integer(4, 4),
                ValueShape::integer(4, 4),
                ValueShape::integer(8, 8),
            ],
            result: Some(ValueShape::integer(8, 8)),
        },
        VirtualMemoryOperation::DarwinMunmap => CallSignature {
            parameters: vec![ValueShape::integer(8, 8), ValueShape::integer(8, 8)],
            result: Some(ValueShape::integer(4, 4)),
        },
        VirtualMemoryOperation::WindowsVirtualAlloc => CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(4, 4),
                ValueShape::integer(4, 4),
            ],
            result: Some(ValueShape::integer(8, 8)),
        },
        VirtualMemoryOperation::WindowsVirtualFree => CallSignature {
            parameters: vec![
                ValueShape::integer(8, 8),
                ValueShape::integer(8, 8),
                ValueShape::integer(4, 4),
            ],
            result: Some(ValueShape::integer(4, 4)),
        },
    };
    admit_exact_foreign_call(signature, declaration, binding, &native_signature)
}

impl TerminalImportAdapter for VirtualMemoryImport {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        self.values.lock().is_ok_and(|values| values.charged())
    }
}

impl TerminalEffectHandler for VirtualMemoryImport {
    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage) = memory.into_buffers()?;
        let invalid = refusal("virtual-memory arguments differ from OS ABI contract");
        let call = call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || call.arguments.len() != self.signature.scalar_parameters.len()
            || !byte_buffers.is_empty()
            || !storage.is_empty()
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
        {
            return Err(invalid());
        }
        let mut values = self
            .values
            .lock()
            .map_err(|_| TerminalEffectRejection::new("virtual-memory ledger is poisoned"))?;
        let scalar = |index: usize| -> Result<i128, TerminalEffectRejection> {
            let expected = self
                .signature
                .scalar_parameters
                .get(index)
                .ok_or_else(invalid)?;
            match call.arguments.get(index) {
                Some(&TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(raw_value),
                }) if ScalarType::Integer(scalar_type) == *expected
                    && scalar_type.admits(IntegerValue::Unsigned(raw_value)) =>
                {
                    i128::try_from(raw_value).map_err(|_| invalid())
                }
                Some(&TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Signed(raw_value),
                }) if ScalarType::Integer(scalar_type) == *expected
                    && scalar_type.admits(IntegerValue::Signed(raw_value)) =>
                {
                    Ok(raw_value)
                }
                _ => Err(invalid()),
            }
        };
        let u64_arg = |index: usize| -> Result<u64, TerminalEffectRejection> {
            let expected = self
                .signature
                .scalar_parameters
                .get(index)
                .ok_or_else(invalid)?;
            match call.arguments.get(index) {
                Some(&TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(raw_value),
                }) if ScalarType::Integer(scalar_type) == *expected
                    && scalar_type.admits(IntegerValue::Unsigned(raw_value)) =>
                {
                    u64::try_from(raw_value).map_err(|_| invalid())
                }
                _ => Err(invalid()),
            }
        };
        match self.operation {
            VirtualMemoryOperation::LinuxMmap => {
                let (addr, len, prot, flags, fd, offset) = (
                    u64_arg(0)?,
                    u64_arg(1)?,
                    u64_arg(2)?,
                    u64_arg(3)?,
                    scalar(4)?,
                    u64_arg(5)?,
                );
                let result_type =
                    IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
                // Only anonymous private RW mappings (`prot = PROT_READ|PROT_WRITE = 3`,
                // `flags = MAP_PRIVATE|MAP_ANONYMOUS = 34`, `fd = -1`, `addr = 0`,
                // `offset = 0`) are modeled; anything else returns `-EINVAL` (-22).
                if addr != 0 || prot != 3 || flags != 34 || fd != -1 || offset != 0 || len == 0 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Signed(-22),
                    }));
                }
                let base = values.allocate_aligned(len, 1, 4096, call.boundary.get())?;
                // Return `-ENOMEM` (-12) when the allocation ledger refuses the request.
                let return_value = if base == 0 {
                    -12
                } else {
                    i128::from(i64::try_from(base).map_err(|_| invalid())?)
                };
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Signed(return_value),
                }))
            }
            VirtualMemoryOperation::DarwinMmap => {
                let (addr, len, prot, flags, fd, offset) = (
                    u64_arg(0)?,
                    u64_arg(1)?,
                    scalar(2)?,
                    scalar(3)?,
                    scalar(4)?,
                    scalar(5)?,
                );
                let result_type =
                    IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
                // Darwin `PROT_READ|PROT_WRITE` = 3, `MAP_PRIVATE|MAP_ANON` = 0x1002 (4098);
                // failures return `MAP_FAILED` (`u64::MAX`).
                if addr != 0 || prot != 3 || flags != 4098 || fd != -1 || offset != 0 || len == 0 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Unsigned(u128::from(u64::MAX)),
                    }));
                }
                let base = values.allocate_aligned(len, 1, 4096, call.boundary.get())?;
                let return_value = if base == 0 { u64::MAX } else { base };
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Unsigned(u128::from(return_value)),
                }))
            }
            VirtualMemoryOperation::WindowsVirtualAlloc => {
                let (addr, size, alloc_type, protect) =
                    (u64_arg(0)?, u64_arg(1)?, u64_arg(2)?, u64_arg(3)?);
                let result_type =
                    IntegerType::new(IntegerSign::Unsigned, 64).map_err(|_| invalid())?;
                // Windows `MEM_COMMIT|MEM_RESERVE` = 0x3000, `PAGE_READWRITE` = 0x04.
                if addr != 0 || alloc_type != 0x3000 || protect != 0x04 || size == 0 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Unsigned(0),
                    }));
                }
                let base = values.allocate_aligned(size, 1, 4096, call.boundary.get())?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Unsigned(u128::from(base)),
                }))
            }
            VirtualMemoryOperation::LinuxMadvise => {
                let _arguments = (u64_arg(0)?, u64_arg(1)?, scalar(2)?);
                // Psi storage has no kernel page mappings. Return -ENOSYS without
                // passing guest addresses to the host or claiming a successful discard.
                let result_type =
                    IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Signed(-38),
                }))
            }
            VirtualMemoryOperation::LinuxMunmap => {
                let (addr, len) = (u64_arg(0)?, u64_arg(1)?);
                let result_type =
                    IntegerType::new(IntegerSign::Signed, 64).map_err(|_| invalid())?;
                if addr == 0 || len == 0 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Signed(-22),
                    }));
                }
                values.release_mapping(addr, len)?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Signed(0),
                }))
            }
            VirtualMemoryOperation::DarwinMunmap => {
                let (addr, len) = (u64_arg(0)?, u64_arg(1)?);
                let result_type =
                    IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
                if addr == 0 || len == 0 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Signed(-1),
                    }));
                }
                values.release_mapping(addr, len)?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Signed(0),
                }))
            }
            VirtualMemoryOperation::WindowsVirtualFree => {
                let (addr, size, free_type) = (u64_arg(0)?, u64_arg(1)?, u64_arg(2)?);
                let result_type =
                    IntegerType::new(IntegerSign::Signed, 32).map_err(|_| invalid())?;
                // Windows `VirtualFree(addr != 0, 0, MEM_RELEASE = 0x8000)` returns BOOL 1 on success, 0 on failure.
                if addr == 0 || size != 0 || free_type != 0x8000 {
                    return Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                        scalar_type: result_type,
                        value: IntegerValue::Signed(0),
                    }));
                }
                values.release(addr)?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: result_type,
                    value: IntegerValue::Signed(1),
                }))
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{BoundaryMachineId, OperationId};
    use terminal_psi::{BoundaryCompletion, BoundaryMachineResult};

    fn make_adapter(
        operation: VirtualMemoryOperation,
        values: Arc<Mutex<AllocationValues>>,
    ) -> VirtualMemoryImport {
        let u64_t = int_type(IntegerSign::Unsigned, 64).unwrap();
        let i64_t = int_type(IntegerSign::Signed, 64).unwrap();
        let u32_t = int_type(IntegerSign::Unsigned, 32).unwrap();
        let i32_t = int_type(IntegerSign::Signed, 32).unwrap();
        let (scalar_parameters, result) = match operation {
            VirtualMemoryOperation::LinuxMmap => {
                (vec![u64_t, u64_t, u64_t, u64_t, i64_t, u64_t], i64_t)
            }
            VirtualMemoryOperation::LinuxMunmap => (vec![u64_t, u64_t], i64_t),
            VirtualMemoryOperation::LinuxMadvise => (vec![u64_t, u64_t, i32_t], i64_t),
            VirtualMemoryOperation::DarwinMmap => {
                (vec![u64_t, u64_t, i32_t, i32_t, i32_t, i64_t], u64_t)
            }
            VirtualMemoryOperation::DarwinMunmap => (vec![u64_t, u64_t], i32_t),
            VirtualMemoryOperation::WindowsVirtualAlloc => {
                (vec![u64_t, u64_t, u32_t, u32_t], u64_t)
            }
            VirtualMemoryOperation::WindowsVirtualFree => (vec![u64_t, u64_t, u32_t], i32_t),
        };
        VirtualMemoryImport {
            boundary: BoundaryMachineId::new(1).unwrap(),
            signature: TerminalImportSignature {
                completion: BoundaryCompletion::NormalReturn,
                scalar_parameters,
                structural_parameters: Vec::new(),
                result: BoundaryMachineResult::Scalar(result.into()),
                normal_qualifications: Vec::new(),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
            },
            operation,
            values,
        }
    }

    fn call_effect(
        arguments: Vec<TerminalScalarValue>,
        result: BoundaryMachineResult,
    ) -> TerminalEffect {
        TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: terminal_interpreter::TerminalEffectWait {
                program: terminal_codec::TerminalExecutionIdentity::portable(
                    terminal_psi::TerminalPsiIdentity {
                        vocabulary_marker: terminal_psi::TerminalModule::for_entry(
                            semantic_vocabulary::MachineId::new(1).unwrap(),
                        )
                        .vocabulary_marker,
                        program_fingerprint: terminal_psi::SemanticFingerprint::from_bytes([0; 32]),
                    },
                ),
                machine: semantic_vocabulary::MachineId::new(1).unwrap(),
                block: semantic_vocabulary::BlockId::new(1).unwrap(),
                operation: OperationId::new(1).unwrap(),
                boundary: BoundaryMachineId::new(1).unwrap(),
            },
            arguments,
            structural_arguments: Vec::new(),
            byte_sequence_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            result,
        }
    }

    fn u64_scalar(value: u64) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 64).unwrap(),
            value: IntegerValue::Unsigned(u128::from(value)),
        }
    }

    fn u32_scalar(value: u32) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Unsigned, 32).unwrap(),
            value: IntegerValue::Unsigned(u128::from(value)),
        }
    }

    fn i64_scalar(value: i64) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Signed, 64).unwrap(),
            value: IntegerValue::Signed(i128::from(value)),
        }
    }

    fn i32_scalar(value: i32) -> TerminalScalarValue {
        TerminalScalarValue::Integer {
            scalar_type: IntegerType::new(IntegerSign::Signed, 32).unwrap(),
            value: IntegerValue::Signed(i128::from(value)),
        }
    }

    #[test]
    fn munmap_and_virtual_free_reject_null_zero_partial_and_malformed_calls() {
        let values = Arc::new(Mutex::new(AllocationValues::default()));
        let mut linux_mmap = make_adapter(VirtualMemoryOperation::LinuxMmap, values.clone());
        let mut linux_munmap = make_adapter(VirtualMemoryOperation::LinuxMunmap, values.clone());
        let mut darwin_munmap = make_adapter(VirtualMemoryOperation::DarwinMunmap, values.clone());
        let mut win_free = make_adapter(VirtualMemoryOperation::WindowsVirtualFree, values.clone());

        // Allocate a 4096-byte mapping via Linux mmap.
        let mmap_effect = call_effect(
            vec![
                u64_scalar(0),
                u64_scalar(4096),
                u64_scalar(3),
                u64_scalar(34),
                i64_scalar(-1),
                u64_scalar(0),
            ],
            linux_mmap.signature.result.clone(),
        );
        let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            value: IntegerValue::Signed(addr),
            ..
        }) = linux_mmap
            .handle_effect(
                &mmap_effect,
                terminal_interpreter::TerminalEffectMemory::empty(),
            )
            .unwrap()
        else {
            panic!("expected signed address");
        };
        assert!(addr > 0);
        let addr = addr as u64;

        // Linux munmap rejects null address and zero length with -EINVAL (-22) without freeing.
        for bad in [(0u64, 4096u64), (addr, 0u64)] {
            let eff = call_effect(
                vec![u64_scalar(bad.0), u64_scalar(bad.1)],
                linux_munmap.signature.result.clone(),
            );
            let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                value: IntegerValue::Signed(rc),
                ..
            }) = linux_munmap
                .handle_effect(&eff, terminal_interpreter::TerminalEffectMemory::empty())
                .unwrap()
            else {
                panic!("expected signed status");
            };
            assert_eq!(rc, -22);
        }

        // Darwin munmap rejects null address and zero length with -1 without freeing.
        for bad in [(0u64, 4096u64), (addr, 0u64)] {
            let eff = call_effect(
                vec![u64_scalar(bad.0), u64_scalar(bad.1)],
                darwin_munmap.signature.result.clone(),
            );
            let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                value: IntegerValue::Signed(rc),
                ..
            }) = darwin_munmap
                .handle_effect(&eff, terminal_interpreter::TerminalEffectMemory::empty())
                .unwrap()
            else {
                panic!("expected signed status");
            };
            assert_eq!(rc, -1);
        }

        // Partial munmap length mismatch is rejected without releasing the mapping.
        let partial_eff = call_effect(
            vec![u64_scalar(addr), u64_scalar(2048)],
            linux_munmap.signature.result.clone(),
        );
        assert!(
            linux_munmap
                .handle_effect(
                    &partial_eff,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );

        // Windows VirtualFree(NULL, 0, MEM_RELEASE) returns 0 (FALSE) instead of 1.
        let null_free = call_effect(
            vec![u64_scalar(0), u64_scalar(0), u32_scalar(0x8000)],
            win_free.signature.result.clone(),
        );
        let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            value: IntegerValue::Signed(rc),
            ..
        }) = win_free
            .handle_effect(
                &null_free,
                terminal_interpreter::TerminalEffectMemory::empty(),
            )
            .unwrap()
        else {
            panic!("expected signed BOOL");
        };
        assert_eq!(rc, 0);

        // Extra trailing arguments and mismatched integer types are rejected.
        let extra_eff = call_effect(
            vec![u64_scalar(addr), u64_scalar(4096), u64_scalar(0)],
            linux_munmap.signature.result.clone(),
        );
        assert!(
            linux_munmap
                .handle_effect(
                    &extra_eff,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        let wrong_type_eff = call_effect(
            vec![u64_scalar(addr), i32_scalar(4096)],
            linux_munmap.signature.result.clone(),
        );
        assert!(
            linux_munmap
                .handle_effect(
                    &wrong_type_eff,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );

        // Mismatched boundary ID and unexpected byte_sequence_arguments are rejected.
        let mut wrong_boundary_eff = call_effect(
            vec![u64_scalar(addr), u64_scalar(4096)],
            linux_munmap.signature.result.clone(),
        );
        if let TerminalEffect::BoundaryCall { site, .. } = &mut wrong_boundary_eff {
            site.boundary = BoundaryMachineId::new(9).unwrap();
        }
        assert!(
            linux_munmap
                .handle_effect(
                    &wrong_boundary_eff,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        let mut extra_bytes_eff = call_effect(
            vec![u64_scalar(addr), u64_scalar(4096)],
            linux_munmap.signature.result.clone(),
        );
        if let TerminalEffect::BoundaryCall {
            byte_sequence_arguments,
            ..
        } = &mut extra_bytes_eff
        {
            byte_sequence_arguments.push(None);
        }
        assert!(
            linux_munmap
                .handle_effect(
                    &extra_bytes_eff,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );

        // Exact-extent munmap succeeds, and a second munmap is rejected.
        let ok_eff = call_effect(
            vec![u64_scalar(addr), u64_scalar(4096)],
            linux_munmap.signature.result.clone(),
        );
        let TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
            value: IntegerValue::Signed(rc),
            ..
        }) = linux_munmap
            .handle_effect(&ok_eff, terminal_interpreter::TerminalEffectMemory::empty())
            .unwrap()
        else {
            panic!("expected signed status");
        };
        assert_eq!(rc, 0);
        assert!(
            linux_munmap
                .handle_effect(&ok_eff, terminal_interpreter::TerminalEffectMemory::empty())
                .is_err()
        );
    }
}

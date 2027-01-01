// We adapt WebAssembly `WasmMemory::grow_pages` and `WasmThreads` atomic
// wait/notify intrinsics for Psi execution.

use std::cell::RefCell;
use std::rc::Rc;

use language_core::sealed_intrinsics::WasmOperation;
use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use terminal_interpreter::{
    TerminalBoundaryStorageBuffer, TerminalEffect, TerminalEffectHandler, TerminalEffectRejection,
    TerminalEffectResult, TerminalImportAdapter, TerminalImportSignature, TerminalScalarValue,
    TerminalStorageContents,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult};

use super::super::TerminalRuntimeError;
use super::{WasmHostState, i32_result, wasi_sleep_ns};

pub(in crate::execution::host_imports) struct WasmIntrinsicImport<'host> {
    boundary: semantic_vocabulary::BoundaryMachineId,
    signature: TerminalImportSignature,
    operation: WasmOperation,
    is_32bit: bool,
    state: Rc<RefCell<WasmHostState<'host>>>, // Shared with WASI adapters for allocation and clock state.
}

impl<'host> WasmIntrinsicImport<'host> {
    // Wait intrinsics only qualify as local/non-blocking when the checked
    // module proves the wait returns immediately without sleeping.
    pub(in crate::execution::host_imports) fn completes_locally(
        &self,
        module: &terminal_psi::TerminalModule,
        root: Option<semantic_vocabulary::MachineId>,
        slot: semantic_vocabulary::BoundaryMachineId,
    ) -> bool {
        match self.operation {
            WasmOperation::MemoryGrow
            | WasmOperation::AtomicNotify
            | WasmOperation::AtomicCellNotify => true,
            WasmOperation::AtomicWait32 => {
                root.is_some_and(|entry| module.wait_is_immediate(entry, slot, 32))
            }
            WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
                root.is_some_and(|entry| module.wait_is_immediate(entry, slot, 64))
            }
        }
    }

    pub(in crate::execution::host_imports) fn admit(
        module: &terminal_psi::TerminalModule,
        declaration: &BoundaryMachineDeclaration,
        state: Rc<RefCell<WasmHostState<'host>>>,
    ) -> Result<Self, TerminalRuntimeError> {
        let (operation, target) =
            terminal_semantics::logical_providers::selected_wasm_operation(module, declaration)
                .map_err(|reason| {
                    TerminalRuntimeError::missing("runtime-wasm-intrinsic", reason)
                })?;
        let profile = target::TargetProfile::from_canonical_target_name(target)
            .map_err(|_| TerminalRuntimeError::InvalidProvision("unknown WebAssembly profile"))?;
        let is_32bit = !profile.is_64bit_wasm();
        let service = (operation != WasmOperation::MemoryGrow)
            .then_some(language_core::core_vocabulary::CoreVocabulary::WaitWakeService);
        super::super::host_services::admit_services(module, declaration, service)?;
        Self::admit_operation(operation, declaration, is_32bit, state)
    }

    fn admit_operation(
        operation: WasmOperation,
        declaration: &BoundaryMachineDeclaration,
        is_32bit: bool,
        state: Rc<RefCell<WasmHostState<'host>>>,
    ) -> Result<Self, TerminalRuntimeError> {
        let u64_t = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64)
                .map_err(|_| TerminalRuntimeError::InvalidProvision("invalid u64 type"))?,
        );
        let u32_t = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32)
                .map_err(|_| TerminalRuntimeError::InvalidProvision("invalid u32 type"))?,
        );
        let i64_t = ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 64)
                .map_err(|_| TerminalRuntimeError::InvalidProvision("invalid i64 type"))?,
        );
        let i32_t = ScalarType::Integer(
            IntegerType::new(IntegerSign::Signed, 32)
                .map_err(|_| TerminalRuntimeError::InvalidProvision("invalid i32 type"))?,
        );

        let (storage_count, parameters, result): (usize, &[ScalarType], ScalarType) =
            match operation {
                WasmOperation::MemoryGrow => (0, &[u64_t], i64_t),
                WasmOperation::AtomicWait32 => (1, &[u32_t, i64_t], i32_t),
                WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
                    (1, &[u64_t, i64_t], i32_t)
                }
                WasmOperation::AtomicNotify | WasmOperation::AtomicCellNotify => {
                    (1, &[u32_t], i32_t)
                }
            };
        if declaration.structural_parameters.len() != storage_count
            || declaration.scalar_parameters != parameters
            || declaration.result != BoundaryMachineResult::Scalar(result.into())
        {
            return Err(TerminalRuntimeError::InvalidProvision(
                "wasm intrinsic declaration does not match any supported WasmMemory/WasmThreads operation",
            ));
        }

        Ok(Self {
            boundary: declaration.id,
            signature: TerminalImportSignature::from(declaration),
            operation,
            is_32bit,
            state,
        })
    }
}

impl TerminalImportAdapter for WasmIntrinsicImport<'_> {
    fn implemented_signature(&self) -> TerminalImportSignature {
        self.signature.clone()
    }

    fn serves_contained_execution(&self) -> bool {
        let state = self.state.borrow();
        let alloc_ok = state
            .allocations
            .lock()
            .is_ok_and(|ledger| ledger.charged());
        let clock_ok = !state.clock.as_ref().is_some_and(|clock| {
            !clock
                .lock()
                .is_ok_and(|env| env.serves_contained_execution())
        });
        alloc_ok && clock_ok
    }
}

impl TerminalEffectHandler for WasmIntrinsicImport<'_> {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _scalar_arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        let arguments: &[usize] = if boundary != self.boundary {
            &[]
        } else {
            match self.operation {
                WasmOperation::MemoryGrow => &[],
                WasmOperation::AtomicWait32
                | WasmOperation::AtomicWait64
                | WasmOperation::AtomicCellWait64
                | WasmOperation::AtomicNotify
                | WasmOperation::AtomicCellNotify => &[0],
            }
        };
        terminal_interpreter::TerminalCallStorageRequirements {
            arguments,
            original: false,
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage) = memory.into_buffers()?;
        if !byte_buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic expects no byte buffers",
            ));
        }
        let TerminalEffect::BoundaryCall {
            site,
            arguments,
            structural_arguments,
            byte_sequence_arguments,
            result,
            ..
        } = effect
        else {
            return Err(TerminalEffectRejection::new(
                "expected boundary call effect",
            ));
        };
        if site.boundary != self.boundary {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic boundary id does not match admitted declaration",
            ));
        }
        if *result != self.signature.result {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic result type does not match admitted declaration",
            ));
        }
        if byte_sequence_arguments.len() != structural_arguments.len()
            || byte_sequence_arguments.iter().any(Option::is_some)
        {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic expects no byte sequence arguments",
            ));
        }
        if arguments.len() != self.signature.scalar_parameters.len() {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic scalar argument count does not match admitted declaration",
            ));
        }
        if structural_arguments.len() != self.signature.structural_parameters.len() {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic structural argument count does not match admitted declaration",
            ));
        }
        match self.operation {
            WasmOperation::MemoryGrow => {
                if !storage.is_empty() {
                    return Err(TerminalEffectRejection::new(
                        "WasmMemory::grow_pages expects no structural buffers",
                    ));
                }
                let delta = exact_u64(arguments, 0)?;
                let state = self.state.borrow();
                let mut allocations = state.allocations.lock().map_err(|_| {
                    TerminalEffectRejection::new("wasm allocation ledger lock poisoned")
                })?;
                let old_pages =
                    allocations.wasm_grow_pages(delta, self.is_32bit, site.boundary.get())?;
                let i64_t = IntegerType::new(IntegerSign::Signed, 64)
                    .map_err(|_| TerminalEffectRejection::new("invalid i64 type"))?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: i64_t,
                    value: IntegerValue::Signed(i128::from(old_pages)),
                }))
            }
            WasmOperation::AtomicWait32 => {
                let current = read_storage_word(storage, 32)?;
                let expected = u64::from(exact_u32(arguments, 0)?);
                let timeout_ns = exact_i64(arguments, 1)?;
                self.wait_word(current, expected, timeout_ns)
            }
            WasmOperation::AtomicWait64 | WasmOperation::AtomicCellWait64 => {
                let current = read_storage_word(storage, 64)?;
                let expected = exact_u64(arguments, 0)?;
                let timeout_ns = exact_i64(arguments, 1)?;
                self.wait_word(current, expected, timeout_ns)
            }
            WasmOperation::AtomicNotify | WasmOperation::AtomicCellNotify => {
                let _ = read_storage_word(storage, 64)?;
                let _count = exact_u32(arguments, 0)?;
                i32_result(0)
            }
        }
    }
}

impl WasmIntrinsicImport<'_> {
    fn wait_word(
        &self,
        current: u64,
        expected: u64,
        timeout_ns: i64,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if current != expected {
            // `memory.atomic.wait*` returns 1 ("not-equal") immediately.
            return i32_result(1);
        }
        // Psi runs single-threaded, so a negative (infinite) timeout on a
        // matching word has no peer thread to wake it and would deadlock forever.
        if timeout_ns < 0 {
            return Err(TerminalEffectRejection::new(
                "infinite Wasm atomic wait on matching word would block single-threaded Psi execution",
            ));
        }
        if timeout_ns > 0 {
            let state = self.state.borrow();
            wasi_sleep_ns(state.clock.as_ref(), timeout_ns as u64)?;
        }
        // `memory.atomic.wait*` returns 2 ("timed-out").
        i32_result(2)
    }
}

fn exact_u32(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u32, TerminalEffectRejection> {
    match arguments.get(argument_index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: value @ IntegerValue::Unsigned(raw_value),
        }) if scalar_type.sign() == IntegerSign::Unsigned
            && scalar_type.bits() == Some(32)
            && scalar_type.admits(*value) =>
        {
            u32::try_from(*raw_value)
                .map_err(|_| TerminalEffectRejection::new("wasm scalar u32 out of range"))
        }
        _ => Err(TerminalEffectRejection::new(
            "expected admitted u32 argument",
        )),
    }
}

fn exact_u64(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<u64, TerminalEffectRejection> {
    match arguments.get(argument_index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: value @ IntegerValue::Unsigned(raw_value),
        }) if scalar_type.sign() == IntegerSign::Unsigned
            && scalar_type.bits() == Some(64)
            && scalar_type.admits(*value) =>
        {
            u64::try_from(*raw_value)
                .map_err(|_| TerminalEffectRejection::new("wasm scalar u64 out of range"))
        }
        _ => Err(TerminalEffectRejection::new(
            "expected admitted u64 argument",
        )),
    }
}

fn exact_i64(
    arguments: &[TerminalScalarValue],
    argument_index: usize,
) -> Result<i64, TerminalEffectRejection> {
    match arguments.get(argument_index) {
        Some(TerminalScalarValue::Integer {
            scalar_type,
            value: value @ IntegerValue::Signed(raw_value),
        }) if scalar_type.sign() == IntegerSign::Signed
            && scalar_type.bits() == Some(64)
            && scalar_type.admits(*value) =>
        {
            i64::try_from(*raw_value)
                .map_err(|_| TerminalEffectRejection::new("wasm scalar i64 out of range"))
        }
        _ => Err(TerminalEffectRejection::new(
            "expected admitted i64 argument",
        )),
    }
}

fn decode_storage_word_scalar(
    scalar: &TerminalScalarValue,
    expected_bit_width: u16,
) -> Result<u64, TerminalEffectRejection> {
    match scalar {
        TerminalScalarValue::Integer { scalar_type, value } => {
            if scalar_type.bits() != Some(expected_bit_width) || !scalar_type.admits(*value) {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads word scalar type does not match expected bit width or bounds",
                ));
            }
            match (expected_bit_width, value) {
                (32, IntegerValue::Unsigned(raw_value)) => u32::try_from(*raw_value)
                    .map(u64::from)
                    .map_err(|_| TerminalEffectRejection::new("word out of range")),
                (32, IntegerValue::Signed(raw_value)) => i32::try_from(*raw_value)
                    .map(|word| u64::from(word as u32))
                    .map_err(|_| TerminalEffectRejection::new("word out of range")),
                (64, IntegerValue::Unsigned(raw_value)) => u64::try_from(*raw_value)
                    .map_err(|_| TerminalEffectRejection::new("word out of range")),
                (64, IntegerValue::Signed(raw_value)) => i64::try_from(*raw_value)
                    .map(|word| word as u64)
                    .map_err(|_| TerminalEffectRejection::new("word out of range")),
                _ => Err(TerminalEffectRejection::new(
                    "unsupported WasmThreads word bit width",
                )),
            }
        }
        TerminalScalarValue::UnsizedBoolean(_)
        | TerminalScalarValue::BooleanBits(_, _)
        | TerminalScalarValue::WideInteger { .. }
        | TerminalScalarValue::IeeeFloat(_)
        | TerminalScalarValue::Callable { .. }
        | TerminalScalarValue::HostAddress { .. }
        | TerminalScalarValue::UndeterminedNaN(_) => Err(TerminalEffectRejection::new(
            "WasmThreads word is not an integer scalar",
        )),
    }
}

fn read_storage_word(
    storage: &[TerminalBoundaryStorageBuffer],
    expected_bit_width: u16,
) -> Result<u64, TerminalEffectRejection> {
    let [buffer] = storage else {
        return Err(TerminalEffectRejection::new(
            "WasmThreads wait/notify requires one structural word argument",
        ));
    };
    match buffer {
        TerminalBoundaryStorageBuffer::Scalar(word_buffer) => {
            if word_buffer.argument_index() != 0 {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads wait/notify word must be structural argument 0",
                ));
            }
            decode_storage_word_scalar(&word_buffer.value(), expected_bit_width)
        }
        TerminalBoundaryStorageBuffer::Structural(word_buffer) => {
            if word_buffer.argument_index() != 0 {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads wait/notify word must be structural argument 0",
                ));
            }
            let [entry] = word_buffer.values() else {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads structural word must hold exactly one scalar cell",
                ));
            };
            let TerminalStorageContents::Scalar { value, .. } = &entry.contents else {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads structural word must be a scalar cell",
                ));
            };
            decode_storage_word_scalar(value, expected_bit_width)
        }
        TerminalBoundaryStorageBuffer::ByteView(_) => Err(TerminalEffectRejection::new(
            "WasmThreads wait/notify cannot read a byte view",
        )),
    }
}

#[cfg(test)]
mod tests {
    use std::sync::{Arc, Mutex};

    use semantic_vocabulary::{
        BlockId, BoundaryMachineId, BoundaryRequirementKind, MachineId, OperationId, PlaceId,
        StructuralTypeId,
    };
    use terminal_interpreter::{TerminalEffectWait, TerminalStructuralValue};
    use terminal_psi::{
        BoundaryCompletion, BoundaryDeclarationRole, BoundaryMachineDeclaration,
        BoundaryParameterKind, NominalDeclarationIdentity, SemanticFingerprint, StructuralAccess,
        StructuralMultiplicity, StructuralParameterDeclaration, TerminalModule,
        TerminalPsiIdentity,
    };

    use super::*;
    use crate::execution::host_imports::filesystem::FilesystemContext;
    use crate::execution::host_imports::io::buffered_output::BufferedStreams;
    use crate::execution::host_imports::storage::allocation::AllocationValues;

    fn test_state() -> Rc<RefCell<WasmHostState<'static>>> {
        let filesystem =
            FilesystemContext::new(crate::execution::TerminalFilesystemDelegation::Unprovided)
                .unwrap();
        Rc::new(RefCell::new(WasmHostState::new(
            BufferedStreams::new(None),
            None,
            None,
            &filesystem,
            None,
            None,
            Vec::new(),
            Arc::new(Mutex::new(AllocationValues::default())),
        )))
    }

    fn declaration(
        id: u64,
        name: &str,
        structural_parameters: Vec<StructuralParameterDeclaration>,
        scalar_parameters: Vec<ScalarType>,
        result: BoundaryMachineResult,
    ) -> BoundaryMachineDeclaration {
        let identity = TerminalModule::declarations()
            .identities
            .into_builder()
            .intern(name);
        let mut parameter_order =
            vec![BoundaryParameterKind::Structural; structural_parameters.len()];
        parameter_order.extend(vec![BoundaryParameterKind::Scalar; scalar_parameters.len()]);
        BoundaryMachineDeclaration {
            id: BoundaryMachineId::new(id).unwrap(),
            declaration: None,
            numeric_intrinsic: None,
            role: BoundaryDeclarationRole::Callable,
            kind: BoundaryRequirementKind::Machine,
            completion: BoundaryCompletion::NormalReturn,
            unconditional_termination: true,
            identity,
            owner: NominalDeclarationIdentity::new(identity),
            attachment: None,
            parameter_order,
            scalar_parameters,
            scalar_secret_parameters: Vec::new(),
            crash_routes: Vec::new(),
            structural_parameters,
            result,
            result_lifetimes: None,
            requires: Vec::new(),
            normal_qualifications: Vec::new(),
            scalar_domain_requirements: Vec::new(),
            membership_requires: Vec::new(),
            membership_ensures: Vec::new(),
            scalar_requires: Vec::new(),
            scalar_ensures: Vec::new(),
            reference_outputs: Vec::new(),
            program_local_root_introductions: Vec::new(),
            content_guarantees: Vec::new(),
            fixed_service_reach: Vec::new(),
            service_reach_is_installation_bound: false,
            owning_service: None,
            published_service_ceiling: Vec::new(),
            published_synchronous_entries: Vec::new(),
        }
    }

    fn test_site(boundary: BoundaryMachineId) -> TerminalEffectWait {
        TerminalEffectWait {
            program: terminal_codec::TerminalExecutionIdentity::portable(TerminalPsiIdentity {
                vocabulary_marker: TerminalModule::for_entry(MachineId::new(1).unwrap())
                    .vocabulary_marker,
                program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
            }),
            machine: MachineId::new(1).unwrap(),
            block: BlockId::new(1).unwrap(),
            operation: OperationId::new(1).unwrap(),
            boundary,
        }
    }

    #[test]
    fn wasi_admission_rejects_missing_authority_and_wrong_preview() {
        use super::super::{WasmImportKind, wasi_p1::WasiP1Op, wasi_p2::WasiP2Op};
        use target::TargetProfile;
        let module = TerminalModule::declarations();
        let import = declaration(
            1,
            "user",
            Vec::new(),
            Vec::new(),
            BoundaryMachineResult::Unit,
        );
        let state = test_state();
        let state = state.borrow();
        let copy = WasmImportKind::WasiP2(WasiP2Op::CabiCopyBytes);
        assert!(
            copy.admit_services(&module, &import, TargetProfile::Wasm32WasiP2, &state)
                .is_ok()
        );
        assert!(
            copy.admit_services(&module, &import, TargetProfile::Wasm32Wasi, &state)
                .is_err()
        );
        assert!(
            WasmImportKind::WasiP1(WasiP1Op::FdWrite)
                .admit_services(&module, &import, TargetProfile::Wasm32Wasi, &state)
                .is_err()
        );
        assert!(
            WasmImportKind::WasiP2(WasiP2Op::CliGetStdout)
                .admit_services(&module, &import, TargetProfile::Wasm32WasiP2, &state)
                .is_err()
        );
    }

    #[test]
    fn wasi_clock_imports_require_host_time_and_reject_unresolved_reach() {
        use super::super::{WasmImportKind, wasi_p1::WasiP1Op, wasi_p2::WasiP2Op};
        use target::TargetProfile;
        let module = TerminalModule::declarations();
        for (operation, target) in [
            (
                WasmImportKind::WasiP1(WasiP1Op::ClockTimeGet),
                TargetProfile::Wasm32Wasi,
            ),
            (
                WasmImportKind::WasiP1(WasiP1Op::PollOneoff),
                TargetProfile::Wasm64Wasi,
            ),
            (
                WasmImportKind::WasiP2(WasiP2Op::PollableBlock),
                TargetProfile::Wasm32WasiP2,
            ),
        ] {
            let mut import = declaration(
                1,
                "Clock",
                Vec::new(),
                Vec::new(),
                BoundaryMachineResult::Unit,
            );
            let state = test_state();
            let mut state = state.borrow_mut();
            assert!(
                operation
                    .admit_services(&module, &import, target, &state)
                    .is_err()
            );
            state.clock = Some(Arc::new(Mutex::new(
                crate::execution::TerminalClockEnvironment::Host,
            )));
            assert!(
                operation
                    .admit_services(&module, &import, target, &state)
                    .is_ok()
            );
            import.owning_service = semantic_vocabulary::ServiceId::new(1);
            let other = semantic_vocabulary::ServiceId::new(2).unwrap();
            import.fixed_service_reach.push(other);
            assert!(
                operation
                    .admit_services(&module, &import, target, &state)
                    .is_err()
            );
            import.fixed_service_reach.clear();
            import.published_service_ceiling.push(other);
            assert!(
                operation
                    .admit_services(&module, &import, target, &state)
                    .is_err()
            );
        }
    }

    #[test]
    fn user_traits_cannot_claim_atomic_operations_by_spelling() {
        let unsigned =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, bits).unwrap());
        let signed =
            |bits| ScalarType::Integer(IntegerType::new(IntegerSign::Signed, bits).unwrap());
        for (name, parameters) in [
            (
                "User::atomic_wait64_wrapper",
                vec![unsigned(64), signed(64)],
            ),
            ("User_atomic_notify::notify", vec![unsigned(32)]),
        ] {
            let mut module = TerminalModule::declarations();
            let mut identities = module.identities.into_builder();
            let mut user = declaration(
                1,
                name,
                vec![StructuralParameterDeclaration {
                    place: PlaceId::new(1).unwrap(),
                    position: 0,
                    structural_type: StructuralTypeId::new(1).unwrap(),
                    multiplicity: StructuralMultiplicity::Unrestricted,
                    access: StructuralAccess::SharedBorrow,
                    qualifications: Vec::new().into(),
                    projected_qualifications: Vec::new().into(),
                    additional_input_qualifications: Vec::new().into(),
                }],
                parameters,
                BoundaryMachineResult::Scalar(signed(32).into()),
            );
            user.kind = BoundaryRequirementKind::Trait;
            user.identity = identities.intern(name);
            user.owning_service = Some(semantic_vocabulary::ServiceId::new(1).unwrap());
            module
                .interfaces
                .services
                .push(terminal_psi::ServiceDeclaration {
                    id: user.owning_service.unwrap(),
                    identity: identities.intern("User"),
                    parents: Vec::new(),
                });
            user.declaration = Some(terminal_psi::CheckedBoundaryCallable {
                service_declaration: [1; 32],
                source: terminal_psi::CheckedMachineDeclaration {
                    crypto_round: None,
                    machine: user.owner.clone(),
                    state: user.owner.clone(),
                    semantic_declaration: user.identity,
                    parameter_types: Vec::new(),
                    callable: user.identity,
                    result_type: identities.intern("i32"),
                    contract: [2; 32],
                    published_may_suspend: false,
                    published_may_block: user.scalar_parameters.len() == 2,
                    specialization: None,
                },
                execution: terminal_psi::CheckedBoundaryExecution::Provider,
                method_arguments: Vec::new(),
                operational_dependencies: None,
            });
            module.identities = identities.build();
            module.interfaces.boundary_machines.push(user.clone());
            assert!(WasmIntrinsicImport::admit(&module, &user, test_state()).is_err());
        }
    }

    #[test]
    fn admit_rejects_grow_pages_with_malformed_signature() {
        let i32_t = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 32).unwrap());
        let u64_t = ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 64).unwrap());
        let i64_t = ScalarType::Integer(IntegerType::new(IntegerSign::Signed, 64).unwrap());

        let wrong_parameter = declaration(
            1,
            "WasmMemory::grow_pages",
            Vec::new(),
            vec![i32_t],
            BoundaryMachineResult::Scalar(i64_t.into()),
        );
        assert!(
            WasmIntrinsicImport::admit_operation(
                WasmOperation::MemoryGrow,
                &wrong_parameter,
                true,
                test_state()
            )
            .is_err()
        );

        let wrong_result = declaration(
            1,
            "WasmMemory::grow_pages",
            Vec::new(),
            vec![u64_t],
            BoundaryMachineResult::Scalar(i32_t.into()),
        );
        assert!(
            WasmIntrinsicImport::admit_operation(
                WasmOperation::MemoryGrow,
                &wrong_result,
                true,
                test_state()
            )
            .is_err()
        );

        let valid = declaration(
            1,
            "WasmMemory::grow_pages",
            Vec::new(),
            vec![u64_t],
            BoundaryMachineResult::Scalar(i64_t.into()),
        );
        assert!(
            WasmIntrinsicImport::admit_operation(
                WasmOperation::MemoryGrow,
                &valid,
                true,
                test_state()
            )
            .is_ok()
        );
    }

    #[test]
    fn wait32_word_decoding_handles_signed_negative_one_and_rejects_bad_width_and_boundary() {
        let u32_t = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let i64_t = IntegerType::new(IntegerSign::Signed, 64).unwrap();
        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let word_type = StructuralTypeId::new(1).unwrap();

        // Signed 32-bit `-1` must decode to `0xFFFF_FFFF` (`u64::from(u32::MAX)`), not
        // sign-extended `u64::MAX`, so Wait32 matches `expected = u32::MAX`.
        let decoded_neg_one = decode_storage_word_scalar(
            &TerminalScalarValue::Integer {
                scalar_type: i32_t,
                value: IntegerValue::Signed(-1),
            },
            32,
        )
        .unwrap();
        assert_eq!(decoded_neg_one, u64::from(u32::MAX));

        // Wrong width (64-bit word on Wait32, 32-bit word on Wait64) and unadmitted values must fail.
        assert!(
            decode_storage_word_scalar(
                &TerminalScalarValue::Integer {
                    scalar_type: u64_t,
                    value: IntegerValue::Unsigned(1),
                },
                32,
            )
            .is_err()
        );
        assert!(
            decode_storage_word_scalar(
                &TerminalScalarValue::Integer {
                    scalar_type: u32_t,
                    value: IntegerValue::Unsigned(1),
                },
                64,
            )
            .is_err()
        );
        assert!(
            decode_storage_word_scalar(
                &TerminalScalarValue::Integer {
                    scalar_type: i32_t,
                    value: IntegerValue::Signed(i128::from(i64::MAX)),
                },
                32,
            )
            .is_err()
        );

        let decl = declaration(
            7,
            "WasmThreads::wait32",
            vec![StructuralParameterDeclaration {
                place: PlaceId::new(1).unwrap(),
                position: 0,
                structural_type: word_type,
                multiplicity: StructuralMultiplicity::Unrestricted,
                access: StructuralAccess::SharedBorrow,
                qualifications: Vec::new().into(),
                projected_qualifications: Vec::new().into(),
                additional_input_qualifications: Vec::new().into(),
            }],
            vec![ScalarType::Integer(u32_t), ScalarType::Integer(i64_t)],
            BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into()),
        );
        let mut import = WasmIntrinsicImport::admit_operation(
            WasmOperation::AtomicWait32,
            &decl,
            true,
            test_state(),
        )
        .unwrap();
        assert_eq!(
            import
                .storage_requirements(BoundaryMachineId::new(7).unwrap(), &[])
                .arguments,
            &[0]
        );
        assert!(
            import
                .storage_requirements(BoundaryMachineId::new(8).unwrap(), &[])
                .arguments
                .is_empty()
        );
        assert_eq!(
            import
                .wait_word(decoded_neg_one, u64::from(u32::MAX), 0)
                .unwrap(),
            i32_result(2).unwrap()
        );

        // Wrong boundary ID must be rejected.
        let wrong_boundary_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: test_site(BoundaryMachineId::new(9).unwrap()),
            arguments: vec![
                TerminalScalarValue::Integer {
                    scalar_type: u32_t,
                    value: IntegerValue::Unsigned(0),
                },
                TerminalScalarValue::Integer {
                    scalar_type: i64_t,
                    value: IntegerValue::Signed(0),
                },
            ],
            structural_arguments: vec![TerminalStructuralValue::minted(1, word_type, Vec::new())],
            byte_sequence_arguments: vec![None],
            completion_receipts: Vec::new(),
            result: BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into()),
        };
        assert!(
            import
                .handle_effect(
                    &wrong_boundary_effect,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );

        // Wait32 must reject a present byte sequence argument or empty byte_sequence_arguments,
        // while accepting `[None]` and proceeding to storage validation.
        let non_null_bytes_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: test_site(BoundaryMachineId::new(7).unwrap()),
            arguments: vec![
                TerminalScalarValue::Integer {
                    scalar_type: u32_t,
                    value: IntegerValue::Unsigned(0),
                },
                TerminalScalarValue::Integer {
                    scalar_type: i64_t,
                    value: IntegerValue::Signed(0),
                },
            ],
            structural_arguments: vec![TerminalStructuralValue::minted(1, word_type, Vec::new())],
            byte_sequence_arguments: vec![Some(vec![1, 2, 3, 4])],
            completion_receipts: Vec::new(),
            result: BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into()),
        };
        let bytes_error = import
            .handle_effect(
                &non_null_bytes_effect,
                terminal_interpreter::TerminalEffectMemory::empty(),
            )
            .unwrap_err();
        assert!(
            format!("{bytes_error:?}").contains("byte sequence"),
            "{bytes_error:?}"
        );

        let none_bytes_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: test_site(BoundaryMachineId::new(7).unwrap()),
            arguments: vec![
                TerminalScalarValue::Integer {
                    scalar_type: u32_t,
                    value: IntegerValue::Unsigned(0),
                },
                TerminalScalarValue::Integer {
                    scalar_type: i64_t,
                    value: IntegerValue::Signed(0),
                },
            ],
            structural_arguments: vec![TerminalStructuralValue::minted(1, word_type, Vec::new())],
            byte_sequence_arguments: vec![None],
            completion_receipts: Vec::new(),
            result: BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into()),
        };
        let storage_error = import
            .handle_effect(
                &none_bytes_effect,
                terminal_interpreter::TerminalEffectMemory::empty(),
            )
            .unwrap_err();
        assert!(
            format!("{storage_error:?}").contains("structural word argument"),
            "{storage_error:?}"
        );

        // Grow pages rejects wrong scalar carrier (`i64` instead of `u64`).
        let grow_declaration = declaration(
            10,
            "WasmMemory::grow_pages",
            Vec::new(),
            vec![ScalarType::Integer(u64_t)],
            BoundaryMachineResult::Scalar(ScalarType::Integer(i64_t).into()),
        );
        let mut grow_import = WasmIntrinsicImport::admit_operation(
            WasmOperation::MemoryGrow,
            &grow_declaration,
            true,
            test_state(),
        )
        .unwrap();
        let wrong_carrier_effect = TerminalEffect::BoundaryCall {
            float_evaluation: terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
            site: test_site(BoundaryMachineId::new(10).unwrap()),
            arguments: vec![TerminalScalarValue::Integer {
                scalar_type: i64_t,
                value: IntegerValue::Signed(1),
            }],
            structural_arguments: Vec::new(),
            byte_sequence_arguments: Vec::new(),
            completion_receipts: Vec::new(),
            result: BoundaryMachineResult::Scalar(ScalarType::Integer(i64_t).into()),
        };
        assert!(
            grow_import
                .handle_effect(
                    &wrong_carrier_effect,
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
    }
}

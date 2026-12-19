// We adapt WebAssembly `WasmMemory::grow_pages` and `WasmThreads` atomic
// wait/notify intrinsics for Psi execution.

use std::cell::RefCell;
use std::rc::Rc;

use semantic_vocabulary::{IntegerSign, IntegerType, IntegerValue, ScalarType};
use terminal_interpreter::{
    TerminalBoundaryByteBuffer, TerminalBoundaryStorageBuffer, TerminalEffect,
    TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult, TerminalImportAdapter,
    TerminalImportSignature, TerminalProgram, TerminalScalarValue, TerminalStorageContents,
};
use terminal_psi::{BoundaryMachineDeclaration, BoundaryMachineResult};

use super::super::TerminalRuntimeError;
use super::{WasmHostState, i32_result, scalar_u32, scalar_u64, wasi_sleep_ns};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum WasmIntrinsicKind {
    MemoryGrow { is_32bit: bool },
    Wait32,
    Wait64,
    AtomicWait64,
    Notify,
    AtomicNotify,
}

pub(in crate::execution::host_imports) struct WasmIntrinsicImport<'host> {
    signature: TerminalImportSignature,
    kind: WasmIntrinsicKind,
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
        match self.kind {
            WasmIntrinsicKind::MemoryGrow { .. }
            | WasmIntrinsicKind::Notify
            | WasmIntrinsicKind::AtomicNotify => true,
            WasmIntrinsicKind::Wait32 => {
                root.is_some_and(|entry| module.wait_is_immediate(entry, slot, 32))
            }
            WasmIntrinsicKind::Wait64 | WasmIntrinsicKind::AtomicWait64 => {
                root.is_some_and(|entry| module.wait_is_immediate(entry, slot, 64))
            }
        }
    }

    pub(in crate::execution::host_imports) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        is_32bit: bool,
        state: Rc<RefCell<WasmHostState<'host>>>,
    ) -> Result<Self, TerminalRuntimeError> {
        let identity = program
            .module()
            .identities
            .text(declaration.identity)
            .unwrap_or("");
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

        let kind = if identity.contains("grow_pages")
            || (declaration.structural_parameters.is_empty()
                && declaration.scalar_parameters == [u64_t]
                && declaration.result == BoundaryMachineResult::Scalar(i64_t.into()))
        {
            WasmIntrinsicKind::MemoryGrow { is_32bit }
        } else if declaration.structural_parameters.len() == 1
            && declaration.scalar_parameters == [u32_t, i64_t]
            && declaration.result == BoundaryMachineResult::Scalar(i32_t.into())
        {
            WasmIntrinsicKind::Wait32
        } else if declaration.structural_parameters.len() == 1
            && declaration.scalar_parameters == [u64_t, i64_t]
            && declaration.result == BoundaryMachineResult::Scalar(i32_t.into())
        {
            if identity.contains("atomic_wait64") {
                WasmIntrinsicKind::AtomicWait64
            } else {
                WasmIntrinsicKind::Wait64
            }
        } else if declaration.structural_parameters.len() == 1
            && declaration.scalar_parameters == [u32_t]
            && declaration.result == BoundaryMachineResult::Scalar(i32_t.into())
        {
            if identity.contains("atomic_notify") {
                WasmIntrinsicKind::AtomicNotify
            } else {
                WasmIntrinsicKind::Notify
            }
        } else {
            return Err(TerminalRuntimeError::InvalidProvision(
                "wasm intrinsic declaration does not match any supported WasmMemory/WasmThreads operation",
            ));
        };

        Ok(Self {
            signature: TerminalImportSignature::from(declaration),
            kind,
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
        let alloc_ok = state.allocations.lock().is_ok_and(|v| v.charged());
        let clock_ok = state
            .clock
            .as_ref()
            .is_none_or(|c| c.lock().is_ok_and(|env| env.serves_contained_execution()));
        alloc_ok && clock_ok
    }
}

impl TerminalEffectHandler for WasmIntrinsicImport<'_> {
    fn storage_requirements(
        &self,
        _boundary: semantic_vocabulary::BoundaryMachineId,
        _scalar_arguments: &[TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        let args: &[usize] = match self.kind {
            WasmIntrinsicKind::MemoryGrow { .. } => &[],
            WasmIntrinsicKind::Wait32
            | WasmIntrinsicKind::Wait64
            | WasmIntrinsicKind::AtomicWait64
            | WasmIntrinsicKind::Notify
            | WasmIntrinsicKind::AtomicNotify => &[0],
        };
        terminal_interpreter::TerminalCallStorageRequirements {
            arguments: args,
            original: false,
        }
    }

    fn handle_effect(&mut self, _effect: &TerminalEffect) -> Result<(), TerminalEffectRejection> {
        Err(TerminalEffectRejection::new(
            "wasm intrinsic requires typed dispatch",
        ))
    }

    fn handle_effect_with_buffers(
        &mut self,
        effect: &TerminalEffect,
        byte_buffers: &mut [TerminalBoundaryByteBuffer],
        storage: &mut [TerminalBoundaryStorageBuffer],
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        if !byte_buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "wasm intrinsic expects no byte buffers",
            ));
        }
        let TerminalEffect::BoundaryCall {
            site, arguments, ..
        } = effect
        else {
            return Err(TerminalEffectRejection::new(
                "expected boundary call effect",
            ));
        };
        match self.kind {
            WasmIntrinsicKind::MemoryGrow { is_32bit } => {
                if !storage.is_empty() {
                    return Err(TerminalEffectRejection::new(
                        "WasmMemory::grow_pages expects no structural buffers",
                    ));
                }
                let delta = scalar_u64(arguments, 0)?;
                let state = self.state.borrow();
                let mut allocs = state.allocations.lock().map_err(|_| {
                    TerminalEffectRejection::new("wasm allocation ledger lock poisoned")
                })?;
                let old_pages = allocs.wasm_grow_pages(delta, is_32bit, site.boundary.get())?;
                let i64_t = IntegerType::new(IntegerSign::Signed, 64)
                    .map_err(|_| TerminalEffectRejection::new("invalid i64 type"))?;
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type: i64_t,
                    value: IntegerValue::Signed(i128::from(old_pages)),
                }))
            }
            WasmIntrinsicKind::Wait32 => {
                let current = read_storage_word(storage)?;
                let expected = u64::from(scalar_u32(arguments, 0)?);
                let timeout_ns = scalar_i64(arguments, 1)?;
                self.wait_word(current, expected, timeout_ns)
            }
            WasmIntrinsicKind::Wait64 | WasmIntrinsicKind::AtomicWait64 => {
                let current = read_storage_word(storage)?;
                let expected = scalar_u64(arguments, 0)?;
                let timeout_ns = scalar_i64(arguments, 1)?;
                self.wait_word(current, expected, timeout_ns)
            }
            WasmIntrinsicKind::Notify | WasmIntrinsicKind::AtomicNotify => {
                let _ = read_storage_word(storage)?;
                let _count = scalar_u32(arguments, 0)?;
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

fn scalar_i64(args: &[TerminalScalarValue], idx: usize) -> Result<i64, TerminalEffectRejection> {
    match args.get(idx) {
        Some(TerminalScalarValue::Integer { value, .. }) => match value {
            IntegerValue::Signed(v) => i64::try_from(*v),
            IntegerValue::Unsigned(v) => i64::try_from(*v),
        }
        .map_err(|_| TerminalEffectRejection::new("wasm scalar i64 out of range")),
        _ => Err(TerminalEffectRejection::new("expected i64 argument")),
    }
}

fn read_storage_word(
    storage: &[TerminalBoundaryStorageBuffer],
) -> Result<u64, TerminalEffectRejection> {
    let [buf] = storage else {
        return Err(TerminalEffectRejection::new(
            "WasmThreads wait/notify requires one structural word argument",
        ));
    };
    let scalar_to_u64 = |scalar: &TerminalScalarValue| -> Result<u64, TerminalEffectRejection> {
        match scalar {
            TerminalScalarValue::Integer {
                value: IntegerValue::Unsigned(v),
                ..
            } => u64::try_from(*v).map_err(|_| TerminalEffectRejection::new("word out of range")),
            TerminalScalarValue::Integer {
                value: IntegerValue::Signed(v),
                ..
            } => Ok(*v as u64),
            TerminalScalarValue::Boolean(_)
            | TerminalScalarValue::WideInteger { .. }
            | TerminalScalarValue::IeeeFloat(_)
            | TerminalScalarValue::Callable { .. }
            | TerminalScalarValue::HostAddress { .. }
            | TerminalScalarValue::UndeterminedNaN(_) => Err(TerminalEffectRejection::new(
                "WasmThreads word is not an integer scalar",
            )),
        }
    };
    match buf {
        TerminalBoundaryStorageBuffer::Scalar(s) => scalar_to_u64(&s.value()),
        TerminalBoundaryStorageBuffer::Structural(s) => {
            let [entry] = s.values() else {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads structural word must hold exactly one scalar cell",
                ));
            };
            let TerminalStorageContents::Scalar { value, .. } = &entry.contents else {
                return Err(TerminalEffectRejection::new(
                    "WasmThreads structural word must be a scalar cell",
                ));
            };
            scalar_to_u64(value)
        }
        TerminalBoundaryStorageBuffer::ByteView(_) => Err(TerminalEffectRejection::new(
            "WasmThreads wait/notify cannot read a byte view",
        )),
    }
}

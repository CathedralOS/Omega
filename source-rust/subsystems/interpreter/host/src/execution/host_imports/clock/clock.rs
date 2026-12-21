// We model explicit snapshot (`TerminalClockSnapshot`) or live host time
// (`Host`, `HostWithin`) for admitted Darwin, Linux, and Windows clock and
// sleep imports.
//
// Admission selects an exact foreign locator or target/syscall pair and
// validates its declaration and ABI; checked calibration, wait splitting, and
// retries remain in guest code. All admitted clock slots share one
// `Arc<Mutex<TerminalClockEnvironment>>`. Snapshot reads never advance the
// clock and finite waits advance both monotonic and Unix nanoseconds; live
// supply reads the executing OS and sleeps in real time. `HostWithin` deducts
// each wait before sleeping and refuses any wait past its remaining ceiling so
// contained guests cannot hold a host thread longer than granted.
//
// Signed and unsigned 32-bit clock IDs share native 32-bit word masking
// (`bits & u32::MAX`) so negative signed IDs retain their bit patterns and
// Linux descriptor-backed clocks still fail validation. Timespec storage is
// selected by native placement and authenticated loans rather than record
// names or host pointers.

// Scope boundary: CPU-time accounting, signal interruption, descriptor-backed
// Linux clocks, `Sleep(INFINITE)`, and descriptor-watching `poll` (`count != 0`
// or negative timeout) are refused because a private snapshot cannot establish
// native latency, signal, or descriptor-readiness equivalence. Darwin
// `nanosleep` rejects invalid durations instead of borrowing Linux's `-EINVAL`
// because Darwin reports errors through libc `errno`.

use std::sync::{Arc, Mutex};

use runtime_abi::NativeBorrowedStorageLayout;
use semantic_vocabulary::{ClosedIntegerType, IntegerValue, ScalarType};
use target_vocabulary::NormalizedForeignCallBinding;
use terminal_interpreter::{
    TerminalEffect, TerminalEffectHandler, TerminalEffectRejection, TerminalEffectResult,
    TerminalImportAdapter, TerminalImportSignature, TerminalProgram, TerminalScalarValue,
};
use terminal_psi::BoundaryMachineDeclaration;

use super::TerminalRuntimeError;
use native_provider_runtime::read_host_clock_nanoseconds;

mod admission;
mod timespec;
mod windows;

#[derive(Clone, Copy)]
pub struct TerminalClockSnapshot {
    pub monotonic_nanoseconds: u64, // Advances only on explicit guest waits; never on reads.
    pub unix_nanoseconds: u64,      // Advances in lockstep with `monotonic_nanoseconds` on waits.
}

#[derive(Clone, Copy)]
pub enum TerminalClockEnvironment {
    Snapshot(TerminalClockSnapshot),
    Host,
    /// Live host time whose waits together may last at most the granted
    /// nanoseconds. A wait past what remains is refused before it starts,
    /// so a guest admitted without producer trust holds its thread no
    /// longer than the host allowed.
    HostWithin {
        remaining_wait_nanoseconds: u64,
    },
}

impl From<TerminalClockSnapshot> for TerminalClockEnvironment {
    fn from(snapshot: TerminalClockSnapshot) -> Self {
        Self::Snapshot(snapshot)
    }
}

#[derive(Clone, Copy)]
enum ClockNamespace {
    Darwin,
    Linux,
    Windows,
}

impl ClockNamespace {
    fn validate_selector(self, selector: u128) -> Result<(), TerminalEffectRejection> {
        match (self, selector) {
            (_, 0)
            | (Self::Darwin, 4 | 5 | 6 | 8 | 9)
            | (Self::Linux, 1 | 4 | 7)
            | (Self::Windows, windows::MONOTONIC) => Ok(()),
            _ => Err(TerminalEffectRejection::new(
                "clock selector requires an unavailable clock environment",
            )),
        }
    }
}

impl TerminalClockSnapshot {
    fn reading(
        &self,
        namespace: ClockNamespace,
        selector: u128,
    ) -> Result<u64, TerminalEffectRejection> {
        namespace.validate_selector(selector)?;
        Ok(if selector == 0 {
            self.unix_nanoseconds
        } else {
            self.monotonic_nanoseconds
        })
    }

    fn advanced(&self, nanoseconds: u64) -> Result<Self, TerminalEffectRejection> {
        Ok(Self {
            monotonic_nanoseconds: self
                .monotonic_nanoseconds
                .checked_add(nanoseconds)
                .ok_or_else(|| TerminalEffectRejection::new("monotonic clock overflow"))?,
            unix_nanoseconds: self
                .unix_nanoseconds
                .checked_add(nanoseconds)
                .ok_or_else(|| TerminalEffectRejection::new("Unix clock overflow"))?,
        })
    }
}

impl TerminalClockEnvironment {
    fn reading(
        &self,
        namespace: ClockNamespace,
        selector: u128,
    ) -> Result<u64, TerminalEffectRejection> {
        match self {
            Self::Snapshot(snapshot) => snapshot.reading(namespace, selector),
            Self::Host | Self::HostWithin { .. } => {
                namespace.validate_selector(selector)?;
                read_host_clock_nanoseconds(selector as u32).map_err(|error| {
                    TerminalEffectRejection::new(format!("host clock observation: {error}"))
                })
            }
        }
    }

    pub(in crate::execution::host_imports) fn wait(
        &mut self,
        nanoseconds: u64,
    ) -> Result<(), TerminalEffectRejection> {
        match self {
            Self::Snapshot(snapshot) => *snapshot = snapshot.advanced(nanoseconds)?,
            Self::Host => std::thread::sleep(std::time::Duration::from_nanos(nanoseconds)),
            Self::HostWithin {
                remaining_wait_nanoseconds,
            } => {
                *remaining_wait_nanoseconds = remaining_wait_nanoseconds
                    .checked_sub(nanoseconds)
                    .ok_or_else(|| {
                    TerminalEffectRejection::new("wait exceeds the granted live wait ceiling")
                })?;
                std::thread::sleep(std::time::Duration::from_nanos(nanoseconds));
            }
        }
        Ok(())
    }

    const fn is_live(&self) -> bool {
        matches!(self, Self::Host | Self::HostWithin { .. })
    }

    pub(in crate::execution::host_imports) const fn serves_contained_execution(&self) -> bool {
        matches!(self, Self::Snapshot(_) | Self::HostWithin { .. })
    }
}

#[derive(Clone, Copy)]
enum ClockImplementation {
    Read,
    ReadTimespec,
    Poll,
    Nanosleep,
    WindowsWord(windows::WindowsWord),
    WindowsSleep,
}

enum ClockOperation {
    Read,
    ReadTimespec(NativeBorrowedStorageLayout),
    Poll,
    Nanosleep(NativeBorrowedStorageLayout),
    WindowsWord(windows::WindowsWord),
    WindowsSleep,
}

pub(super) struct ClockImport {
    signature: TerminalImportSignature,
    boundary: semantic_vocabulary::BoundaryMachineId,
    namespace: ClockNamespace,
    operation: ClockOperation,
    clock: Arc<Mutex<TerminalClockEnvironment>>,
}

impl ClockImport {
    // A timer poll or finite Windows Sleep can neither wait on a descriptor
    // nor request an indefinite delay, and refuses a busy clock. Other clock
    // operations need separate review.
    pub(super) fn is_timer_wait(&self) -> bool {
        matches!(
            self.operation,
            ClockOperation::Poll | ClockOperation::WindowsSleep
        )
    }

    // Clock reads observe only the admitted clock environment and write at most
    // one validated output word/timespec without waiting or descriptor I/O.
    pub(super) fn is_synchronous_read(&self) -> bool {
        matches!(
            self.operation,
            ClockOperation::Read | ClockOperation::ReadTimespec(_) | ClockOperation::WindowsWord(_)
        )
    }

    pub(super) fn admit(
        program: &TerminalProgram,
        declaration: &BoundaryMachineDeclaration,
        binding: &NormalizedForeignCallBinding,
        storage_layouts: &[NativeBorrowedStorageLayout],
        clock: Option<Arc<Mutex<TerminalClockEnvironment>>>,
    ) -> Result<Option<Self>, TerminalRuntimeError> {
        let Some((namespace, implementation)) = admission::select(binding)? else {
            return Ok(None);
        };
        let signature = TerminalImportSignature::from(declaration);
        let operation = admission::validate(
            program,
            declaration,
            binding,
            &signature,
            implementation,
            namespace,
            storage_layouts,
        )?;
        let clock = clock.ok_or_else(|| {
            TerminalRuntimeError::missing(
                "runtime-clock",
                "no isolated clock snapshot was supplied",
            )
        })?;
        let selected_target = binding
            .foreign_import_locator()
            .map(|locator| locator.target())
            .or_else(|| binding.system_call().map(|call| call.target));
        let host_target = target::TargetProfile::host_if_supported();
        if clock
            .lock()
            .map_err(|_| {
                TerminalRuntimeError::InvalidProvision("clock environment lock is poisoned")
            })?
            .is_live()
            && (host_target.is_none() || selected_target != host_target)
        {
            return Err(TerminalRuntimeError::missing(
                "runtime-clock",
                "live clock supply requires the exact executing host target",
            ));
        }
        Ok(Some(Self {
            signature,
            boundary: declaration.id,
            namespace,
            operation,
            clock,
        }))
    }
}

fn selector(
    arguments: &[TerminalScalarValue],
    signature: &TerminalImportSignature,
) -> Result<u128, TerminalEffectRejection> {
    let invalid =
        super::refusal("internal compiler error: clock selector does not match its installed type");
    let [TerminalScalarValue::Integer { scalar_type, value }] = arguments else {
        return Err(invalid());
    };
    let closed = ClosedIntegerType::try_from(*scalar_type).map_err(|_| invalid())?;
    if signature.scalar_parameters.as_slice() != [ScalarType::Integer(*scalar_type)]
        || closed.bits() != 32
        || closed.is_address()
        || !scalar_type.admits(*value)
    {
        return Err(invalid());
    }
    let bits = match value {
        IntegerValue::Signed(value) => *value as u128,
        IntegerValue::Unsigned(value) => *value,
    };
    Ok(bits & u128::from(u32::MAX))
}

fn status_result(
    signature: &TerminalImportSignature,
    status: i128,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    if signature.result.is_unit() {
        return Ok(TerminalEffectResult::Unit);
    }
    let Some(ScalarType::Integer(scalar_type)) = signature.result.scalar() else {
        return Err(TerminalEffectRejection::new(
            "clock status has no integer carrier",
        ));
    };
    let value = IntegerValue::Signed(status);
    if !scalar_type.admits(value) {
        return Err(TerminalEffectRejection::new(
            "clock status exceeds its declared carrier",
        ));
    }
    Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
        scalar_type,
        value,
    }))
}

fn wait(
    clock: &Arc<Mutex<TerminalClockEnvironment>>,
    signature: &TerminalImportSignature,
    nanoseconds: u64,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    let mut clock = clock
        .lock()
        .map_err(|_| TerminalEffectRejection::new("clock snapshot lock is poisoned"))?;
    let result = status_result(signature, 0)?;
    clock.wait(nanoseconds)?;
    Ok(result)
}

fn wait_timer(
    clock: &Arc<Mutex<TerminalClockEnvironment>>,
    signature: &TerminalImportSignature,
    nanoseconds: u64,
) -> Result<TerminalEffectResult, TerminalEffectRejection> {
    // Never park this invocation behind another clock user.
    let mut clock = clock
        .try_lock()
        .map_err(|_| TerminalEffectRejection::new("timer clock is unavailable"))?;
    let result = status_result(signature, 0)?;
    clock.wait(nanoseconds)?;
    Ok(result)
}

// A snapshot is private modeled time. Live time serves contained execution
// only under a wait ceiling the host granted.
import_signature_via_clone!(ClockImport, contained: |adapter| adapter
    .clock
    .lock()
    .is_ok_and(|clock| clock.serves_contained_execution()));

impl TerminalEffectHandler for ClockImport {
    fn storage_requirements(
        &self,
        boundary: semantic_vocabulary::BoundaryMachineId,
        _arguments: &[terminal_interpreter::TerminalScalarValue],
    ) -> terminal_interpreter::TerminalCallStorageRequirements<'_> {
        terminal_interpreter::TerminalCallStorageRequirements {
            original: false,
            arguments: if boundary != self.boundary {
                &[]
            } else {
                match self.operation {
                    ClockOperation::ReadTimespec(_) | ClockOperation::Nanosleep(_) => &[0],
                    ClockOperation::Read
                    | ClockOperation::Poll
                    | ClockOperation::WindowsWord(_)
                    | ClockOperation::WindowsSleep => &[],
                }
            },
        }
    }

    fn handle_effect(
        &mut self,
        effect: &TerminalEffect,
        memory: terminal_interpreter::TerminalEffectMemory<'_>,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let (byte_buffers, storage_buffers) = memory.into_buffers()?;
        if !byte_buffers.is_empty() {
            return Err(TerminalEffectRejection::new(
                "clock imports do not accept byte-view arguments",
            ));
        }
        match &self.operation {
            ClockOperation::ReadTimespec(layout) => timespec::read(
                effect,
                storage_buffers,
                self.boundary,
                &self.signature,
                layout,
                &self.clock,
                self.namespace,
            ),
            ClockOperation::Nanosleep(layout) => timespec::sleep(
                effect,
                storage_buffers,
                self.boundary,
                &self.signature,
                layout,
                &self.clock,
                self.namespace,
            ),
            ClockOperation::WindowsWord(word) => windows::write_word(
                effect,
                storage_buffers,
                self.boundary,
                &self.signature,
                &self.clock,
                *word,
            ),
            _ if storage_buffers.is_empty() => self.read_scalar(effect),
            ClockOperation::Read | ClockOperation::Poll | ClockOperation::WindowsSleep => Err(
                TerminalEffectRejection::new("scalar clock imports do not accept borrowed storage"),
            ),
        }
    }
}

impl ClockImport {
    fn read_scalar(
        &mut self,
        effect: &TerminalEffect,
    ) -> Result<TerminalEffectResult, TerminalEffectRejection> {
        let invalid = super::refusal("clock operands differ from the installed contract");
        let call = super::call_operands(effect, invalid)?;
        if *call.boundary != self.boundary
            || *call.result != self.signature.result
            || !call.structural_arguments.is_empty()
            || !call.byte_sequence_arguments.is_empty()
            || call.arguments.len() != self.signature.scalar_parameters.len()
            || !call.arguments.iter().zip(&self.signature.scalar_parameters).all(|(value, expected)| {
                value.scalar_type() == *expected && matches!(value,
                    TerminalScalarValue::Integer { scalar_type, value } if scalar_type.admits(*value))
            })
        {
            return Err(invalid());
        }
        match &self.operation {
            ClockOperation::Read => {
                let selector = selector(call.arguments, &self.signature)?;
                let reading = self
                    .clock
                    .lock()
                    .map_err(|_| TerminalEffectRejection::new("clock snapshot lock is poisoned"))?
                    .reading(self.namespace, selector)?;
                let Some(ScalarType::Integer(scalar_type)) = self.signature.result.scalar() else {
                    return Err(invalid());
                };
                Ok(TerminalEffectResult::Scalar(TerminalScalarValue::Integer {
                    scalar_type,
                    value: IntegerValue::Unsigned(u128::from(reading)),
                }))
            }
            ClockOperation::ReadTimespec(_)
            | ClockOperation::Nanosleep(_)
            | ClockOperation::WindowsWord(_) => Err(TerminalEffectRejection::new(
                "clock storage operations require authenticated borrowed storage",
            )),
            ClockOperation::WindowsSleep => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(milliseconds),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                wait_timer(
                    &self.clock,
                    &self.signature,
                    windows::sleep_nanoseconds(*milliseconds)?,
                )
            }
            ClockOperation::Poll => {
                let [
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(descriptors),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Unsigned(count),
                        ..
                    },
                    TerminalScalarValue::Integer {
                        value: IntegerValue::Signed(milliseconds),
                        ..
                    },
                ] = call.arguments
                else {
                    return Err(invalid());
                };
                if *descriptors != 0 {
                    return Err(TerminalEffectRejection::new(
                        "poll does not admit a non-null descriptor array pointer",
                    ));
                }
                wait_timer(
                    &self.clock,
                    &self.signature,
                    timer_duration(*count, *milliseconds)?,
                )
            }
        }
    }
}

fn timer_duration(count: u128, milliseconds: i128) -> Result<u64, TerminalEffectRejection> {
    if count != 0 || milliseconds < 0 {
        return Err(TerminalEffectRejection::new(
            "poll requires descriptor custody or an indefinite-wait model",
        ));
    }
    u64::try_from(milliseconds)
        .ok()
        .and_then(|ms| ms.checked_mul(1_000_000))
        .ok_or_else(|| TerminalEffectRejection::new("poll duration exceeds modeled nanoseconds"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use semantic_vocabulary::{IntegerSign, IntegerType, MachineId, ValueId, WidthParameter};
    use terminal_psi::{BoundaryCompletion, BoundaryMachineResult};

    #[test]
    fn timer_delays_are_finite_and_have_no_descriptors() {
        let limit = i128::from(u64::MAX / 1_000_000);
        assert_eq!(timer_duration(0, 0).unwrap(), 0);
        assert_eq!(
            timer_duration(0, limit).unwrap(),
            u64::MAX / 1_000_000 * 1_000_000
        );
        for (count, ms) in [
            (1, 0),
            (1 << 32, 0),
            (0, -1),
            (0, limit + 1),
            (0, i128::MAX),
        ] {
            assert!(timer_duration(count, ms).is_err());
        }
    }

    fn signature(integer: IntegerType) -> TerminalImportSignature {
        TerminalImportSignature {
            completion: BoundaryCompletion::NormalReturn,
            scalar_parameters: vec![ScalarType::Integer(integer)],
            structural_parameters: vec![],
            result: BoundaryMachineResult::Unit,
            result_reference_regions: vec![],
            result_lifetimes: None,
            normal_qualifications: vec![],
        }
    }

    #[test]
    fn clock_selector_requires_a_closed_exact_32_bit_carrier() {
        let signed = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let unsigned = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        for (scalar_type, value, expected) in [
            (signed, IntegerValue::Signed(-1), u128::from(u32::MAX)),
            (unsigned, IntegerValue::Unsigned(7), 7),
        ] {
            assert_eq!(
                selector(
                    &[TerminalScalarValue::Integer { scalar_type, value }],
                    &signature(scalar_type)
                ),
                Ok(expected)
            );
        }
        for scalar_type in [
            IntegerType::parameterized(
                IntegerSign::Signed,
                WidthParameter {
                    owner: MachineId::new(7).unwrap(),
                    value: ValueId::new(11).unwrap(),
                },
            ),
            IntegerType::new(IntegerSign::Signed, 16).unwrap(),
            IntegerType::address(64).unwrap(),
        ] {
            assert!(
                selector(
                    &[TerminalScalarValue::Integer {
                        scalar_type,
                        value: match scalar_type.sign() {
                            semantic_vocabulary::IntegerSign::Signed => IntegerValue::Signed(0),
                            semantic_vocabulary::IntegerSign::Unsigned => IntegerValue::Unsigned(0),
                        },
                    }],
                    &signature(scalar_type)
                )
                .is_err()
            );
        }
    }

    // Waits under a ceiling draw it down and a wait past what remains is
    // refused before it sleeps; only a ceilinged live clock or a snapshot
    // serves a contained guest.
    #[test]
    fn a_live_wait_ceiling_refuses_waits_past_what_remains() {
        let mut clock = TerminalClockEnvironment::HostWithin {
            remaining_wait_nanoseconds: 1_000,
        };
        assert!(clock.serves_contained_execution() && clock.is_live());
        clock.wait(600).unwrap();
        clock.wait(400).unwrap();
        assert!(clock.wait(1).is_err());
        assert!(matches!(
            clock,
            TerminalClockEnvironment::HostWithin {
                remaining_wait_nanoseconds: 0
            }
        ));
        assert!(!TerminalClockEnvironment::Host.serves_contained_execution());
        assert!(
            TerminalClockEnvironment::Snapshot(TerminalClockSnapshot {
                monotonic_nanoseconds: 0,
                unix_nanoseconds: 0,
            })
            .serves_contained_execution()
        );
    }

    #[test]
    fn windows_sleep_and_poll_are_the_only_serial_timer_waits() {
        let unsigned = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let make = |namespace, operation| ClockImport {
            signature: signature(unsigned),
            boundary: semantic_vocabulary::BoundaryMachineId::new(1).unwrap(),
            namespace,
            operation,
            clock: Arc::new(Mutex::new(TerminalClockEnvironment::Snapshot(
                TerminalClockSnapshot {
                    monotonic_nanoseconds: 0,
                    unix_nanoseconds: 0,
                },
            ))),
        };
        assert!(make(ClockNamespace::Linux, ClockOperation::Poll).is_timer_wait());
        assert!(!make(ClockNamespace::Linux, ClockOperation::Poll).is_synchronous_read());
        assert!(make(ClockNamespace::Windows, ClockOperation::WindowsSleep).is_timer_wait());
        assert!(!make(ClockNamespace::Windows, ClockOperation::WindowsSleep).is_synchronous_read());
        assert!(!make(ClockNamespace::Darwin, ClockOperation::Read).is_timer_wait());
        assert!(make(ClockNamespace::Darwin, ClockOperation::Read).is_synchronous_read());
        assert!(
            !make(
                ClockNamespace::Windows,
                ClockOperation::WindowsWord(windows::WindowsWord::Counter),
            )
            .is_timer_wait()
        );
        assert!(
            make(
                ClockNamespace::Windows,
                ClockOperation::WindowsWord(windows::WindowsWord::Counter),
            )
            .is_synchronous_read()
        );
        let timespec_layout = NativeBorrowedStorageLayout::new(
            semantic_vocabulary::StructuralTypeId::new(1).unwrap(),
            16,
            8,
            [],
            [],
            [],
        );
        assert!(
            !make(
                ClockNamespace::Linux,
                ClockOperation::ReadTimespec(timespec_layout.clone()),
            )
            .is_timer_wait()
        );
        assert!(
            make(
                ClockNamespace::Linux,
                ClockOperation::ReadTimespec(timespec_layout.clone()),
            )
            .is_synchronous_read()
        );
        assert!(
            !make(
                ClockNamespace::Linux,
                ClockOperation::Nanosleep(timespec_layout.clone()),
            )
            .is_timer_wait()
        );
        assert!(
            !make(
                ClockNamespace::Linux,
                ClockOperation::Nanosleep(timespec_layout),
            )
            .is_synchronous_read()
        );
    }

    #[test]
    fn timer_wait_advances_snapshot_and_refuses_busy_clock() {
        let unsigned = IntegerType::new(IntegerSign::Unsigned, 32).unwrap();
        let sig = signature(unsigned);
        let clock = Arc::new(Mutex::new(TerminalClockEnvironment::Snapshot(
            TerminalClockSnapshot {
                monotonic_nanoseconds: 10,
                unix_nanoseconds: 20,
            },
        )));
        assert_eq!(
            wait_timer(&clock, &sig, windows::sleep_nanoseconds(5).unwrap()),
            Ok(TerminalEffectResult::Unit)
        );
        {
            let guard = clock.lock().unwrap();
            assert!(matches!(
                *guard,
                TerminalClockEnvironment::Snapshot(TerminalClockSnapshot {
                    monotonic_nanoseconds: 5_000_010,
                    unix_nanoseconds: 5_000_020,
                })
            ));
            let busy = wait_timer(&clock, &sig, windows::sleep_nanoseconds(1).unwrap());
            assert!(busy.is_err());
        }
    }

    #[test]
    fn poll_rejects_non_null_descriptor_pointer_and_mismatched_boundary() {
        use semantic_vocabulary::{BlockId, BoundaryMachineId, OperationId};
        use terminal_interpreter::TerminalEffectWait;
        use terminal_psi::{SemanticFingerprint, TerminalModule, TerminalPsiIdentity};

        let u64_t = IntegerType::new(IntegerSign::Unsigned, 64).unwrap();
        let i32_t = IntegerType::new(IntegerSign::Signed, 32).unwrap();
        let boundary = BoundaryMachineId::new(1).unwrap();
        let other_boundary = BoundaryMachineId::new(2).unwrap();
        let result = BoundaryMachineResult::Scalar(ScalarType::Integer(i32_t).into());
        let mut adapter = ClockImport {
            signature: TerminalImportSignature {
                completion: BoundaryCompletion::NormalReturn,
                scalar_parameters: vec![
                    ScalarType::Integer(u64_t),
                    ScalarType::Integer(u64_t),
                    ScalarType::Integer(i32_t),
                ],
                structural_parameters: Vec::new(),
                result: result.clone(),
                result_reference_regions: Vec::new(),
                result_lifetimes: None,
                normal_qualifications: Vec::new(),
            },
            boundary,
            namespace: ClockNamespace::Linux,
            operation: ClockOperation::Poll,
            clock: Arc::new(Mutex::new(TerminalClockEnvironment::Snapshot(
                TerminalClockSnapshot {
                    monotonic_nanoseconds: 0,
                    unix_nanoseconds: 0,
                },
            ))),
        };
        let make_effect =
            |target_boundary: BoundaryMachineId, descriptors: u128| TerminalEffect::BoundaryCall {
                float_evaluation:
                    terminal_interpreter::float_result_policy::FloatEvaluation::Runtime,
                site: TerminalEffectWait {
                    program: terminal_codec::TerminalExecutionIdentity::portable(
                        TerminalPsiIdentity {
                            vocabulary_marker: TerminalModule::for_entry(
                                MachineId::new(1).unwrap(),
                            )
                            .vocabulary_marker,
                            program_fingerprint: SemanticFingerprint::from_bytes([0; 32]),
                        },
                    ),
                    machine: MachineId::new(1).unwrap(),
                    block: BlockId::new(1).unwrap(),
                    operation: OperationId::new(1).unwrap(),
                    boundary: target_boundary,
                },
                arguments: vec![
                    TerminalScalarValue::Integer {
                        scalar_type: u64_t,
                        value: IntegerValue::Unsigned(descriptors),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: u64_t,
                        value: IntegerValue::Unsigned(0),
                    },
                    TerminalScalarValue::Integer {
                        scalar_type: i32_t,
                        value: IntegerValue::Signed(5),
                    },
                ],
                structural_arguments: Vec::new(),
                byte_sequence_arguments: Vec::new(),
                completion_receipts: Vec::new(),
                result: result.clone(),
            };
        assert!(
            adapter
                .handle_effect(
                    &make_effect(boundary, 0),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_ok()
        );
        assert!(
            adapter
                .handle_effect(
                    &make_effect(boundary, 16),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
        assert!(
            adapter
                .handle_effect(
                    &make_effect(other_boundary, 0),
                    terminal_interpreter::TerminalEffectMemory::empty()
                )
                .is_err()
        );
    }
}

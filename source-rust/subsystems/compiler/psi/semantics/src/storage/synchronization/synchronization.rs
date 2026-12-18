// Anchor for `storage::synchronization`: verifies that activation-private
// atomic waits, concurrent lock orders, interrupt preemption, and protocol
// compositions make progress.
//
// Pipeline across submodules: `spin` derives `SpinWait` predicates from
// retrying machines; `private_cells` follows definite execution from a selected
// entry to catch waits on unchanged activation-private storage; `lock_order`
// collects and checks lock-order and interrupt-preemption edges; `composition`
// checks cooperating signal and finite-capacity pool protocols; `component` and
// `selected` lift summaries across call boundaries; and `sync_model` supplies
// the Layer 3 universal (`∀`) witness-checking kernel. This file also defines
// `Scalar`, a compact copyable subset of `TerminalScalarValue` restricted to
// machine-sized scalars because atomic cells and synchronization conditions
// never operate on wide integers or host addresses.

// Scope boundary: definite-execution tracing stops wherever an operation might
// publish an alias, mutate storage outside our model, or divert control flow.
// `Scalar::from_terminal` returns `None` for wide integers, host addresses, and
// undetermined NaNs so callers stay conservative.

// `sync_executable` (`PSISYNC\x01`) and `sync_executable_v2` (`PSISYNC\x02`)
// serialize standalone worker evidence streams and rank certificates for the
// synchronization checker.

mod async_workers;
mod component;
mod composition;
mod facts;
#[path = "lock_order/lock_order.rs"]
mod lock_order;
#[path = "private_cells/private_cells.rs"]
mod private_cells;
#[path = "progress/progress.rs"]
mod progress;
mod selected;
#[path = "spin/spin.rs"]
mod spin;
pub mod sync_executable;
pub mod sync_executable_v2;
#[path = "sync_model/sync_model.rs"]
mod sync_model;

pub use component::{component_lock_order, component_normal_effects, component_spin_wait};
pub use composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolComposition, ProtocolStep, SignalId,
};
pub use lock_order::{
    LockOrderEdge, LockOrderSummary, LockResource, LockSubject, check_concurrent_lock_order,
    check_installed_interrupts, check_interrupt_preemption, lock_order_summary,
    lock_order_summary_masked,
};
pub use private_cells::{NormalEffects, PausedCall, ProgressStart, private_wait_failure};
pub use progress::{PrivateWaitFailure, ProgressFailure, ProgressScope};
pub use selected::{SelectedCall, selected_spin_wait};
pub use spin::{SpinWait, spin_wait};

/// Compact, copyable scalar tracked by synchronization and progress analysis.
/// Atomic cells and synchronization conditions operate on fixed machine-sized
/// scalars, never on arbitrary-width multiword values.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Scalar {
    Boolean(bool),
    Integer {
        scalar_type: semantic_vocabulary::IntegerType,
        value: semantic_vocabulary::IntegerValue,
    },
    IeeeFloat(semantic_vocabulary::IeeeFloatValue),
    Callable {
        contract: semantic_vocabulary::CallableContractId,
        descriptor: semantic_vocabulary::MachineDescriptorId,
    },
}

impl Scalar {
    fn selected_machine(
        self,
        catalog: &terminal_psi::TerminalCallableCatalog,
        expected: semantic_vocabulary::CallableContractId,
    ) -> Option<semantic_vocabulary::MachineId> {
        let Self::Callable {
            contract,
            descriptor,
        } = self
        else {
            return None;
        };
        catalog.contract(expected)?;
        let selected = catalog.descriptor(descriptor)?;
        (contract == expected && selected.contract == expected).then_some(selected.machine)
    }

    fn zero(scalar_type: semantic_vocabulary::ScalarType) -> Option<Self> {
        match scalar_type {
            semantic_vocabulary::ScalarType::Callable(_) => None,
            semantic_vocabulary::ScalarType::Boolean => Some(Self::Boolean(false)),
            semantic_vocabulary::ScalarType::Integer(integer_type) => Some(Self::Integer {
                scalar_type: integer_type,
                value: integer_type.zero(),
            }),
            semantic_vocabulary::ScalarType::IeeeFloat(format) => {
                Some(Self::IeeeFloat(match format {
                    semantic_vocabulary::IeeeFloatFormat::Binary32 => {
                        semantic_vocabulary::IeeeFloatValue::Binary32(0)
                    }
                    semantic_vocabulary::IeeeFloatFormat::Binary64 => {
                        semantic_vocabulary::IeeeFloatValue::Binary64(0)
                    }
                }))
            }
        }
    }

    const fn scalar_type(self) -> semantic_vocabulary::ScalarType {
        match self {
            Self::Boolean(_) => semantic_vocabulary::ScalarType::Boolean,
            Self::Integer { scalar_type, .. } => {
                semantic_vocabulary::ScalarType::Integer(scalar_type)
            }
            Self::IeeeFloat(value) => semantic_vocabulary::ScalarType::IeeeFloat(value.format()),
            Self::Callable { contract, .. } => semantic_vocabulary::ScalarType::Callable(contract),
        }
    }

    fn into_terminal(self) -> crate::entry_values::TerminalScalarValue {
        match self {
            Self::Boolean(value) => crate::entry_values::TerminalScalarValue::Boolean(value),
            Self::Integer { scalar_type, value } => {
                crate::entry_values::TerminalScalarValue::Integer { scalar_type, value }
            }
            Self::IeeeFloat(value) => crate::entry_values::TerminalScalarValue::IeeeFloat(value),
            Self::Callable {
                contract,
                descriptor,
            } => crate::entry_values::TerminalScalarValue::Callable {
                contract,
                descriptor,
            },
        }
    }

    fn from_terminal(value: crate::entry_values::TerminalScalarValue) -> Option<Self> {
        Some(match value {
            crate::entry_values::TerminalScalarValue::Boolean(value) => Self::Boolean(value),
            crate::entry_values::TerminalScalarValue::Integer { scalar_type, value } => {
                Self::Integer { scalar_type, value }
            }
            crate::entry_values::TerminalScalarValue::IeeeFloat(value) => Self::IeeeFloat(value),
            crate::entry_values::TerminalScalarValue::Callable {
                contract,
                descriptor,
            } => Self::Callable {
                contract,
                descriptor,
            },
            crate::entry_values::TerminalScalarValue::WideInteger { .. }
            | crate::entry_values::TerminalScalarValue::HostAddress { .. }
            | crate::entry_values::TerminalScalarValue::UndeterminedNaN(_) => return None,
        })
    }

    fn atomic_read_modify_write(
        operation: terminal_psi::AtomicReadModifyWrite,
        prior: Self,
        operand: Self,
    ) -> Option<Self> {
        crate::atomic_read_modify_write(operation, prior.into_terminal(), operand.into_terminal())
            .and_then(Self::from_terminal)
    }
}

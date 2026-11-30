//! A wait on unchanged activation-private storage has no external releaser.
//! Follow definite execution from the selected entry. Stop where another
//! operation might publish an alias, change the storage, or divert execution.

mod component;
mod composition;
mod facts;
mod lock_order;
mod private_cells;
mod progress;
mod selected;
mod spin;

pub use component::{component_lock_order, component_normal_effects, component_spin_wait};
pub use composition::{
    CapacityPool, ParticipantProtocol, PoolId, ProtocolComposition, ProtocolStep, SignalId,
};
pub use lock_order::{
    LockOrderEdge, LockOrderSummary, LockResource, LockSubject, check_concurrent_lock_order,
    check_interrupt_preemption, check_lock_order, lock_order_summary, lock_order_summary_masked,
};
pub use private_cells::{NormalEffects, PausedCall, ProgressStart, private_wait_failure};
pub use progress::{PrivateWaitFailure, ProgressFailure, ProgressScope};
pub use selected::{SelectedCall, selected_spin_wait};
pub use spin::{SpinWait, spin_wait};

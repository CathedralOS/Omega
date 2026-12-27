// Architectural effects beyond operand views, register units, stack and flow.
// Selector-dependent MSR effects are resolved separately at the call site.
use super::MachineAlternativeFamily;
use super::alternative_family::with_machine_alternative_families;
use calling_conventions::{MachineState, MachineStateSet};
use target::Architecture;

/// Stable tags participate in encoded effect identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[repr(u8)]
pub enum ImplicitMachineState {
    None = 0,
    ControlRead = 1,
    ControlWrite = 2,
    SegmentRead = 3,
    SegmentWrite = 4,
    SegmentReload = 5,
    FxSave = 6,
    FxRestore = 7,
    PrivilegeReturn = 8,
}

impl ImplicitMachineState {
    /// Returns all state used and the subset overwritten.
    pub fn effects(self) -> (MachineStateSet, MachineStateSet) {
        use MachineState::{
            ControlState, ExtendedState, Flags, InstructionPointer, SegmentState, StackPointer,
            VectorRegisters,
        };
        let empty = MachineStateSet::empty();
        let write = |states| (states, states);
        match self {
            Self::None => (empty, empty),
            Self::ControlRead => (MachineStateSet::new([ControlState]), empty),
            Self::ControlWrite => write(MachineStateSet::new([ControlState])),
            Self::SegmentRead => (MachineStateSet::new([SegmentState]), empty),
            Self::SegmentWrite => write(MachineStateSet::new([SegmentState])),
            Self::SegmentReload => (
                MachineStateSet::new([ControlState, SegmentState]),
                MachineStateSet::new([SegmentState]),
            ),
            Self::FxSave => (
                MachineStateSet::new([VectorRegisters, ExtendedState, ControlState]),
                empty,
            ),
            Self::FxRestore => write(MachineStateSet::new([
                VectorRegisters,
                ExtendedState,
                ControlState,
            ])),
            Self::PrivilegeReturn => write(MachineStateSet::new([
                ControlState,
                SegmentState,
                Flags,
                InstructionPointer,
                StackPointer,
            ])),
        }
    }
}

// Payloads select identity tags, but implicit state is uniform across each family.
macro_rules! define_implicit_state {
    (@ignore $payload:ident) => { _ };
    ($( $variant:ident $( ( $bind:ident : $payload:ident ) )? => $tag:expr, $state:ident $( on $target:ident )?; )*) => {
        impl MachineAlternativeFamily {
            pub const fn implicit_state(self, architecture: Architecture) -> ImplicitMachineState {
                match self {
                    $(
                        Self::$variant $( (define_implicit_state!(@ignore $payload)) )? => {
                            $(
                                if !matches!(architecture, Architecture::$target) {
                                    return ImplicitMachineState::None;
                                }
                            )?
                            ImplicitMachineState::$state
                        }
                    )*
                }
            }
        }
    };
}

with_machine_alternative_families!(define_implicit_state);

//! Preserve typed, validated identities while removing alignment padding.
//! Local and frame forms share a flat tag space to avoid nested discriminants.
use crate::{
    FrameStorageSlotId as Frame, LocalStorageSlotId as Local, OutgoingArgumentSlotId,
    OutgoingArgumentSlotRole, VirtualRegisterId,
};
use semantic_vocabulary::{BlockId, EdgeId, InvocationSite, OperationId, PlaceId, ValueId};

#[repr(C, packed)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct Unaligned<T: Copy>(T);

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SelectedLocalSlot(LocalFields);
impl std::fmt::Debug for SelectedLocalSlot {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.expand().fmt(formatter)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub struct SelectedFrameSlot(FrameFields);
impl std::fmt::Debug for SelectedFrameSlot {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        self.expand().fmt(formatter)
    }
}

macro_rules! slots {
    (local { $($variant:ident { $($field:ident: $ty:ty),+ }),+ }
     outgoing { $($site:ident ($id:ty) => $argument:ident, $copy:ident);+ }) => {
        #[derive(Debug,Clone,Copy,PartialEq,Eq)]
        enum LocalFields {
            $($variant { $($field: Unaligned<$ty>),+ }),+
        }
        #[derive(Debug,Clone,Copy,PartialEq,Eq)]
        enum FrameFields {
            $($variant { $($field: Unaligned<$ty>),+ },)+
            ActivationBase,
            Incoming(Unaligned<u32>, Unaligned<u32>),
            $($argument(Unaligned<$id>,Unaligned<u32>), $copy(Unaligned<$id>,Unaligned<u32>),)+
            CleanupArgument(Unaligned<EdgeId>,Unaligned<u32>,Unaligned<u32>),
            CleanupCopy(Unaligned<EdgeId>,Unaligned<u32>,Unaligned<u32>),
        }
        impl From<Local> for SelectedLocalSlot {
            fn from(slot:Local)->Self {
                Self(match slot {
                    $(Local::$variant { $($field),+ } => LocalFields::$variant { $($field:Unaligned($field)),+ }),+
                })
            }
        }
        impl SelectedLocalSlot {
            pub const fn expand(self)->Local {
                match self.0 {
                    $(LocalFields::$variant { $($field),+ } => Local::$variant { $($field:$field.0),+ }),+
                }
            }
        }
        impl From<Frame> for SelectedFrameSlot {
            fn from(slot:Frame)->Self {
                use FrameFields as Fields;
                use OutgoingArgumentSlotRole::{Argument,ValueCopy};
                Self(match slot {
                    Frame::Local(local)=>match local {
                        $(Local::$variant { $($field),+ } => Fields::$variant { $($field:Unaligned($field)),+ }),+
                    },
                    Frame::ActivationBase=>Fields::ActivationBase,
                    Frame::Incoming{parameter_index,abi_stack_byte_offset}=>Fields::Incoming(Unaligned(parameter_index),Unaligned(abi_stack_byte_offset)),
                    Frame::Outgoing(OutgoingArgumentSlotId{invocation_site,argument_index,role})=> match (invocation_site,role) {
                        $((InvocationSite::$site(id),Argument)=>Fields::$argument(Unaligned(id),Unaligned(argument_index)),
                          (InvocationSite::$site(id),ValueCopy)=>Fields::$copy(Unaligned(id),Unaligned(argument_index)),)+
                        (InvocationSite::Cleanup{edge,action_ordinal},Argument)=>Fields::CleanupArgument(Unaligned(edge),Unaligned(action_ordinal),Unaligned(argument_index)),
                        (InvocationSite::Cleanup{edge,action_ordinal},ValueCopy)=>Fields::CleanupCopy(Unaligned(edge),Unaligned(action_ordinal),Unaligned(argument_index)),
                    }
                })
            }
        }
        impl SelectedFrameSlot {
            pub const fn expand(self)->Frame {
                use FrameFields as Fields;
                use OutgoingArgumentSlotRole::{Argument,ValueCopy};
                const fn outgoing(invocation_site:InvocationSite,argument_index:u32,role:OutgoingArgumentSlotRole)->Frame {
                    Frame::Outgoing(OutgoingArgumentSlotId{invocation_site,argument_index,role})
                }
                match self.0 {
                    $(Fields::$variant { $($field),+ } => Frame::Local(Local::$variant { $($field:$field.0),+ }),)+
                    Fields::ActivationBase=>Frame::ActivationBase,
                    Fields::Incoming(index,offset)=>Frame::Incoming{parameter_index:index.0,abi_stack_byte_offset:offset.0},
                    $(Fields::$argument(id,index)=>outgoing(InvocationSite::$site(id.0),index.0,Argument),
                      Fields::$copy(id,index)=>outgoing(InvocationSite::$site(id.0),index.0,ValueCopy),)+
                    Fields::CleanupArgument(edge,ordinal,index)=>outgoing(InvocationSite::Cleanup{edge:edge.0,action_ordinal:ordinal.0},index.0,Argument),
                    Fields::CleanupCopy(edge,ordinal,index)=>outgoing(InvocationSite::Cleanup{edge:edge.0,action_ordinal:ordinal.0},index.0,ValueCopy),
                }
            }
        }
    }
}
slots! {
local {
    InvocationResult { edge: EdgeId },
    InvocationArgument { edge: EdgeId, argument_index: u32 },
    StructuralParameter { place: PlaceId },
    StructuralBlockParameter { block: BlockId, place: PlaceId },
    Spill { register: VirtualRegisterId },
    Structural { operation: OperationId, place: PlaceId },
    StructuralCallArgument { operation: OperationId, argument_index: u32 },
    EdgeSnapshot { edge: EdgeId, binding_index: u32 },
    Boundary { operation: OperationId },
    BoundaryResult { operation: OperationId },
    Inlined { call_site: u32, slot_index: u32 },
    WideScalar { value: ValueId },
    WideScratch { operation: OperationId, slot: u32 }
}
outgoing {
    Operation(OperationId) => OperationArgument, OperationCopy;
    ExternalCompletion(EdgeId) => CompletionArgument, CompletionCopy;
    InvokeNoNormal(EdgeId) => InvokeArgument, InvokeCopy
}
}
const _: () = assert!(size_of::<SelectedFrameSlot>() == 17);
const _: () = assert!(size_of::<SelectedLocalSlot>() == 17);

#[test]
fn slots_preserve_full_width_identities_and_cleanup_roles() {
    let edge = EdgeId::new(u64::MAX).unwrap();
    let operation = OperationId::new(u64::MAX - 1).unwrap();
    let place = PlaceId::new(u64::MAX).unwrap();
    for local in [
        Local::InvocationResult { edge },
        Local::InvocationArgument {
            edge,
            argument_index: u32::MAX,
        },
        Local::StructuralParameter { place },
        Local::StructuralBlockParameter {
            block: BlockId::new(u64::MAX - 2).unwrap(),
            place,
        },
        Local::Spill {
            register: VirtualRegisterId(u32::MAX),
        },
        Local::Structural { operation, place },
        Local::StructuralCallArgument {
            operation,
            argument_index: u32::MAX,
        },
        Local::EdgeSnapshot {
            edge,
            binding_index: u32::MAX,
        },
        Local::Boundary { operation },
        Local::BoundaryResult { operation },
        Local::Inlined {
            call_site: u32::MAX,
            slot_index: 0,
        },
        Local::WideScalar {
            value: ValueId::new(u64::MAX).unwrap(),
        },
        Local::WideScratch {
            operation,
            slot: u32::MAX,
        },
    ] {
        assert_eq!(SelectedLocalSlot::from(local).expand(), local);
        assert_eq!(
            SelectedFrameSlot::from(Frame::Local(local)).expand(),
            Frame::Local(local)
        );
    }
    for slot in [
        Frame::ActivationBase,
        Frame::Incoming {
            parameter_index: u32::MAX,
            abi_stack_byte_offset: 17,
        },
    ] {
        assert_eq!(SelectedFrameSlot::from(slot).expand(), slot);
    }
    for invocation_site in [
        InvocationSite::Operation(operation),
        InvocationSite::ExternalCompletion(edge),
        InvocationSite::InvokeNoNormal(edge),
        InvocationSite::Cleanup {
            edge,
            action_ordinal: u32::MAX,
        },
    ] {
        for role in [
            OutgoingArgumentSlotRole::Argument,
            OutgoingArgumentSlotRole::ValueCopy,
        ] {
            let slot = Frame::Outgoing(OutgoingArgumentSlotId {
                invocation_site,
                argument_index: u32::MAX - 1,
                role,
            });
            assert_eq!(SelectedFrameSlot::from(slot).expand(), slot);
        }
    }
}

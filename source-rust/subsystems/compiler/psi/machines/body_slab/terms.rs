use super::{MachineBodySlab, Span32, TermRow, Terminator, append, push};
use crate::{StructuralArgument, SuccessorEdge};
use semantic_vocabulary::{
    BlockId, BoundaryMachineId, ContractId, CrashCause, EdgeId, ExternalCompletionKind, MachineId,
    PlaceId, ServiceId, ValueId,
};

// The first field is the primary edge, condition or place. Return rows
// carry their cleanup span inline and need no payload entry.
macro_rules! term_rows {
    ($($variant:ident {
        $primary:ident: $identity:ident,
        $($field:ident: $ty:ty $(=> $column:ident)?),*
    })*) => {
        #[derive(Debug, Clone, Copy, PartialEq, Eq)]
        #[repr(u8)]
        pub enum TermTag { Return, ReturnUnit, $($variant,)* }

        pub(super) enum TermPayload {
            $($variant { $($field: $ty,)* },)*
        }

        impl MachineBodySlab {
            pub(super) fn pack_term(&mut self, term: &Terminator) -> TermRow {
                let mut row = TermRow {
                    tag: 0, flags: 0, _pad: 0, primary_id: 0, aux_a: 0, aux_b: 0, aux_c: 0,
                };
                let (tag, primary) = match term {
                    Terminator::Return { edge, value, cleanup_actions } => {
                        let span = append(&mut self.cleanup, cleanup_actions);
                        row.aux_a = span.start;
                        row.aux_b = span.len;
                        row.aux_c = value.get();
                        (TermTag::Return, edge.get())
                    }
                    Terminator::ReturnUnit { edge, cleanup_actions } => {
                        let span = append(&mut self.cleanup, cleanup_actions);
                        row.aux_a = span.start;
                        row.aux_b = span.len;
                        (TermTag::ReturnUnit, edge.get())
                    }
                    $(Terminator::$variant { $primary, $($field,)* } => {
                        let payload = TermPayload::$variant {
                            $($field: store_field!(self, $field $(, $column)?),)*
                        };
                        row.aux_a = push(&mut self.term_payloads, payload);
                        (TermTag::$variant, $primary.get())
                    })*
                };
                row.tag = tag as u8;
                row.primary_id = match u32::try_from(primary) {
                    Ok(raw) => raw,
                    Err(_) => {
                        row.flags |= 1;
                        push(&mut self.wide_ids, primary)
                    }
                };
                row
            }
        }

        impl TermRow {
            pub fn decode_terminator(&self, slab: &MachineBodySlab) -> Terminator {
                let primary = slab.expand(self.primary_id, self.flags.into(), 1);
                let cleanup = || Span32 { start: self.aux_a, len: self.aux_b }
                    .slice(&slab.cleanup).to_vec().into();
                match self.tag {
                    tag if tag == TermTag::Return as u8 => Terminator::Return {
                        edge: EdgeId::new(primary).expect("return edge"),
                        value: ValueId::new(self.aux_c).expect("return value"),
                        cleanup_actions: cleanup(),
                    },
                    tag if tag == TermTag::ReturnUnit as u8 => Terminator::ReturnUnit {
                        edge: EdgeId::new(primary).expect("return edge"),
                        cleanup_actions: cleanup(),
                    },
                    $(tag if tag == TermTag::$variant as u8 => {
                        let TermPayload::$variant { $($field,)* } =
                            &slab.term_payloads[self.aux_a as usize]
                            else { panic!("mismatched terminator payload") };
                        Terminator::$variant {
                            $primary: $identity::new(primary).expect("terminator identity"),
                            $($field: load_field!(slab, $field $(, $column)?),)*
                        }
                    })*
                    invalid => panic!("invalid terminator tag {invalid}"),
                }
            }
        }
    };
}

term_rows! {
    EliminateEmpty { edge: EdgeId, source: PlaceId, path: Span32 => path_segments }
    InvokeNoNormal {
        edge: EdgeId,
        static_reach_binding: Option<u32>,
        required_contract: Option<ContractId>,
        callee: MachineId,
        arguments: Span32 => value_ids,
        erased_arguments: Span32 => scalar_terms,
        erased_proof_arguments: Span32 => proof_terms,
        structural_arguments: Span32 => structural_args,
        claim_transfers: Span32 => claim_transfers,
        requirement_obligations: Span32 => obligations,
        crash_continuations: Span32 => crash_buckets
    }
    ExternalCompletion {
        edge: EdgeId,
        boundary: BoundaryMachineId,
        kind: ExternalCompletionKind,
        arguments: Span32 => value_ids,
        structural_arguments: Span32 => structural_args,
        requirement_obligations: Span32 => obligations,
        frontier_lower_bound: Span32 => claims
    }
    Jump {
        edge: EdgeId,
        target: BlockId,
        arguments: Span32 => value_ids,
        erased_arguments: Span32 => scalar_terms,
        erased_proof_arguments: Span32 => proof_terms,
        structural_arguments: Span32 => structural_args,
        cleanup_actions: Span32 => cleanup
    }
    Conditional {
        condition: ValueId,
        when_true: crate::SlabItem<SuccessorEdge>,
        when_false: crate::SlabItem<SuccessorEdge>
    }
    StructuralCase { source: PlaceId, path: Span32 => path_segments, cases: Span32 => cases }
    ReturnStructural {
        edge: EdgeId,
        source: PlaceId,
        returned_claims: Span32 => returned_claims,
        cleanup_actions: Span32 => cleanup
    }
    Crash {
        edge: EdgeId,
        cause: CrashCause,
        site_guard: Span32 => guards,
        frontier_lower_bound: Span32 => claims
    }
    PrivilegeExit {
        edge: EdgeId,
        machine_control: ServiceId,
        interrupt_control: ServiceId,
        kind: language_core::inline_assembly::AsmPrivilegeExitKind,
        operands: Span32 => value_ids,
        restored_registers: Option<StructuralArgument>
    }
}

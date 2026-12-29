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
            pub fn term_tag(&self) -> Option<TermTag> {
                const TAGS: &[TermTag] = &[TermTag::Return, TermTag::ReturnUnit, $(TermTag::$variant,)*];
                TAGS.get(self.tag as usize).copied()
            }

            fn payload<'body>(&self, slab: &'body MachineBodySlab) -> Option<&'body TermPayload> {
                match self.term_tag().expect("invalid terminator tag") {
                    TermTag::Return | TermTag::ReturnUnit => None,
                    $(TermTag::$variant => {
                        let payload = &slab.term_payloads[self.aux_a as usize];
                        assert!(matches!(payload, TermPayload::$variant { .. }), "invalid terminator payload");
                        Some(payload)
                    })*
                }
            }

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

impl TermRow {
    pub fn direct_callee(&self, slab: &MachineBodySlab) -> Option<MachineId> {
        if let Some(TermPayload::InvokeNoNormal { callee, .. }) = self.payload(slab) {
            Some(*callee)
        } else {
            None
        }
    }
    pub fn has_static_reach_binding(&self, slab: &MachineBodySlab) -> bool {
        matches!(
            self.payload(slab),
            Some(TermPayload::InvokeNoNormal {
                static_reach_binding: Some(_),
                ..
            })
        )
    }
    fn visit_edges(
        &self,
        slab: &MachineBodySlab,
        mut visit: impl FnMut(BlockId, &[StructuralArgument]),
    ) {
        match self.payload(slab) {
            Some(TermPayload::Jump {
                target,
                structural_arguments,
                ..
            }) => visit(*target, structural_arguments.slice(&slab.structural_args)),
            Some(TermPayload::Conditional {
                when_true,
                when_false,
            }) => {
                for edge in [when_true, when_false] {
                    visit(edge.target, &edge.structural_arguments)
                }
            }
            Some(TermPayload::StructuralCase { cases, .. }) => {
                for edge in cases.slice(&slab.cases) {
                    visit(edge.target, &edge.structural_arguments)
                }
            }
            None
            | Some(
                TermPayload::EliminateEmpty { .. }
                | TermPayload::InvokeNoNormal { .. }
                | TermPayload::ExternalCompletion { .. }
                | TermPayload::ReturnStructural { .. }
                | TermPayload::Crash { .. }
                | TermPayload::PrivilegeExit { .. },
            ) => {}
        }
    }
    pub fn visit_successor_targets(&self, slab: &MachineBodySlab, mut visit: impl FnMut(BlockId)) {
        self.visit_edges(slab, |target, _| visit(target))
    }
    pub fn visit_execution_storage_roots(
        &self,
        slab: &MachineBodySlab,
        mut visit: impl FnMut(PlaceId),
    ) {
        match self.payload(slab) {
            Some(
                TermPayload::InvokeNoNormal {
                    structural_arguments,
                    ..
                }
                | TermPayload::ExternalCompletion {
                    structural_arguments,
                    ..
                },
            ) => {
                for argument in structural_arguments.slice(&slab.structural_args) {
                    visit(argument.place)
                }
            }
            Some(
                TermPayload::EliminateEmpty { source, .. }
                | TermPayload::ReturnStructural { source, .. },
            ) => visit(*source),
            Some(TermPayload::StructuralCase { .. }) => visit(
                PlaceId::new(slab.expand(self.primary_id, self.flags.into(), 1))
                    .expect("case root"),
            ),
            Some(TermPayload::PrivilegeExit {
                restored_registers, ..
            }) => {
                if let Some(argument) = restored_registers {
                    visit(argument.place)
                }
            }
            None
            | Some(
                TermPayload::Jump { .. }
                | TermPayload::Conditional { .. }
                | TermPayload::Crash { .. },
            ) => {}
        }
        self.visit_edges(slab, |_, arguments| {
            for argument in arguments {
                visit(argument.place)
            }
        })
    }
}

impl TermRow {
    pub fn visit_cleanup_callees(
        &self,
        slab: &MachineBodySlab,
        mut visit: impl FnMut(MachineId),
    ) -> bool {
        let mut invokes = |actions: &[crate::TerminalAffineCleanupAction]| {
            let mut found = false;
            for action in actions {
                if let Some(callee) = action.invoked_machine() {
                    visit(callee);
                    found = true;
                }
            }
            found
        };
        match self.payload(slab) {
            None => invokes(
                Span32 {
                    start: self.aux_a,
                    len: self.aux_b,
                }
                .slice(&slab.cleanup),
            ),
            Some(TermPayload::Jump {
                cleanup_actions, ..
            }) => invokes(cleanup_actions.slice(&slab.cleanup)),
            Some(TermPayload::ReturnStructural {
                returned_claims,
                cleanup_actions,
                ..
            }) => (returned_claims.len != 0) | invokes(cleanup_actions.slice(&slab.cleanup)),
            Some(TermPayload::Conditional {
                when_true,
                when_false,
            }) => invokes(&when_true.cleanup_actions) | invokes(&when_false.cleanup_actions),
            Some(TermPayload::StructuralCase { cases, .. }) => cases
                .slice(&slab.cases)
                .iter()
                .fold(false, |found, edge| found | invokes(&edge.cleanup_actions)),
            Some(TermPayload::InvokeNoNormal {
                claim_transfers, ..
            }) => claim_transfers.len != 0,
            Some(
                TermPayload::EliminateEmpty { .. }
                | TermPayload::ExternalCompletion { .. }
                | TermPayload::Crash { .. }
                | TermPayload::PrivilegeExit { .. },
            ) => false,
        }
    }
}

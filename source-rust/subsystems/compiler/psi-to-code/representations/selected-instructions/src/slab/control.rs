use super::*;
use SelectedTerminator as Term;
use std::ops::Range;

fn append<T: Clone>(column: &mut Vec<T>, values: &[T]) -> Range<usize> {
    let start = column.len();
    column.extend_from_slice(values);
    start..column.len()
}

pub(super) struct SuccMeta {
    role: SelectedSuccessorRole,
    source: BlockId,
    edge: Option<EdgeId>,
    bindings_end: u32,
    structural: Range<usize>,
    case: Option<SelectedStructuralCaseEdge>,
    work: Range<usize>,
}
pub(super) struct TermMeta {
    origin: SelectedBlockOrigin,
    detail: Detail,
}
#[derive(Clone)]
enum Detail {
    None,
    Edge(EdgeId),
    Operation(OperationId),
    Crash(EdgeId, terminal_psi::CrashCause, Range<usize>, Range<usize>),
    Exit(EdgeId, terminal_psi::PrivilegeExitKind),
}

impl SelSlab {
    fn push_successor(&mut self, edge: &SelectedSuccessor) {
        let bindings_start = offset(self.edge_bindings.len());
        self.edge_bindings.extend_from_slice(&edge.bindings);
        let role_and_flags = match edge.role {
            SelectedSuccessorRole::Semantic => 0,
            SelectedSuccessorRole::OperationContinuation { .. } => 1,
            SelectedSuccessorRole::EdgeTransferContinuation => 2,
            SelectedSuccessorRole::CaseDispatchContinuation => 3,
        };
        let cold_edge_idx = push(
            &mut self.cold_succ_meta,
            SuccMeta {
                role: edge.role,
                source: edge.source_target,
                edge: edge.psi_edge,
                bindings_end: offset(self.edge_bindings.len()),
                structural: append(&mut self.structural_bindings, &edge.structural_bindings),
                case: edge.structural_case.clone(),
                work: append(&mut self.edge_work, &edge.work),
            },
        );
        self.successors.push(SelSucc {
            target_block: edge.block.0,
            source_target: edge.source_target.get() as u32,
            bindings_start,
            bindings_len: u16::try_from(edge.bindings.len()).unwrap_or(u16::MAX),
            role_and_flags,
            psi_edge: edge.psi_edge.map_or(0, |id| id.get() as u32),
            cold_edge_idx,
        });
    }
    pub fn successor(&self, row: &SelSucc) -> SelectedSuccessor {
        let meta = &self.cold_succ_meta[row.cold_edge_idx as usize];
        SelectedSuccessor {
            role: meta.role,
            psi_edge: meta.edge,
            block: SelectedBlockId(row.target_block),
            source_target: meta.source,
            bindings: self.edge_bindings[row.bindings_start as usize..meta.bindings_end as usize]
                .to_vec(),
            structural_bindings: self.structural_bindings[meta.structural.clone()].to_vec(),
            structural_case: meta.case.clone(),
            work: self.edge_work[meta.work.clone()].to_vec(),
        }
    }
    pub fn push_block(&mut self, block: &SelectedBlock) {
        let inst_start = offset(self.instructions.len());
        for instruction in &block.instructions {
            self.push_instruction(instruction);
        }
        let term_inst_idx =
            self.push_instruction(control_flow::terminator_instruction(&block.terminator));
        let succ_start = offset(self.successors.len());
        let successors = control_flow::terminator_successors(&block.terminator);
        self.opt_flags.observe_block(block, !self.blocks.is_empty());
        for edge in &*successors {
            self.push_successor(edge);
        }
        let (term_tag, detail) = match &block.terminator {
            Term::EliminateEmpty { psi_edge, .. } => (0, Detail::Edge(*psi_edge)),
            Term::InvokeNoNormal { psi_edge, .. } => (1, Detail::Edge(*psi_edge)),
            Term::OperationInvokeNoNormal { operation, .. } => (2, Detail::Operation(*operation)),
            Term::OperationTrap { operation, .. } => (3, Detail::Operation(*operation)),
            Term::Crash {
                psi_edge,
                cause,
                site_guard,
                frontier_lower_bound,
                ..
            } => (
                4,
                Detail::Crash(
                    *psi_edge,
                    *cause,
                    append(&mut self.crash_guards, site_guard),
                    append(&mut self.crash_frontiers, frontier_lower_bound),
                ),
            ),
            Term::PrivilegeExit { psi_edge, kind, .. } => (5, Detail::Exit(*psi_edge, *kind)),
            Term::HostedExitProcess {
                completion_edge, ..
            } => (6, Detail::Edge(*completion_edge)),
            Term::Jump { .. } => (7, Detail::None),
            Term::ConditionalBranch { .. } => (8, Detail::None),
            Term::ConditionalBranchZero { .. } => (9, Detail::None),
            Term::ConditionalBranchU64LessThan { .. } => (10, Detail::None),
            Term::ConditionalBranchI64LessThan { .. } => (11, Detail::None),
            Term::ConditionalBranchU64GreaterOrEqual { .. } => (12, Detail::None),
            Term::ConditionalBranchI64GreaterOrEqual { .. } => (13, Detail::None),
            Term::ConditionalBranchU64LessOrEqual { .. } => (14, Detail::None),
            Term::ConditionalBranchU64GreaterThan { .. } => (15, Detail::None),
            Term::Return {
                psi_return_edge, ..
            } => (16, Detail::Edge(*psi_return_edge)),
            Term::TailCall {
                psi_return_edge, ..
            } => (17, Detail::Edge(*psi_return_edge)),
        };
        let origin_and_flags = match block.origin {
            SelectedBlockOrigin::Source(_) => 0,
            SelectedBlockOrigin::Operation { .. } => 1,
            SelectedBlockOrigin::CaseDispatch { .. } => 2,
            SelectedBlockOrigin::EdgeTransfer { .. } => 3,
        };
        let cold_term_idx = push(
            &mut self.cold_term_meta,
            TermMeta {
                origin: block.origin,
                detail,
            },
        );
        self.blocks.push(SelBlock {
            id: block.id.0,
            inst_start,
            inst_len: term_inst_idx - inst_start,
            term_inst_idx,
            succ_start,
            origin_payload: block.source_block().get() as u32,
            succ_len: successors.len() as u16,
            term_tag,
            origin_and_flags,
            cold_term_idx,
        });
    }
    pub fn block(&self, row: &SelBlock) -> SelectedBlock {
        let meta = &self.cold_term_meta[row.cold_term_idx as usize];
        let instruction = self.instruction(&self.instructions[row.term_inst_idx as usize]);
        let start = row.succ_start as usize;
        let edges = &self.successors[start..start + usize::from(row.succ_len)];
        let terminator = match (row.term_tag, meta.detail.clone()) {
            (0, Detail::Edge(psi_edge)) => Term::EliminateEmpty {
                instruction,
                psi_edge,
            },
            (1, Detail::Edge(psi_edge)) => Term::InvokeNoNormal {
                instruction,
                psi_edge,
            },
            (2, Detail::Operation(operation)) => Term::OperationInvokeNoNormal {
                instruction,
                operation,
            },
            (3, Detail::Operation(operation)) => Term::OperationTrap {
                instruction,
                operation,
            },
            (4, Detail::Crash(psi_edge, cause, site_guard, frontier_lower_bound)) => Term::Crash {
                instruction,
                psi_edge,
                cause,
                site_guard: self.crash_guards[site_guard].to_vec(),
                frontier_lower_bound: self.crash_frontiers[frontier_lower_bound].to_vec(),
            },
            (5, Detail::Exit(psi_edge, kind)) => Term::PrivilegeExit {
                instruction,
                psi_edge,
                kind,
            },
            (6, Detail::Edge(completion_edge)) => Term::HostedExitProcess {
                instruction,
                completion_edge,
            },
            (7, Detail::None) => Term::Jump {
                instruction,
                successor: self.successor(&edges[0]),
            },
            (8, Detail::None) => Term::ConditionalBranch {
                instruction,
                when_nonzero: self.successor(&edges[0]),
                when_zero: self.successor(&edges[1]),
            },
            (9, Detail::None) => Term::ConditionalBranchZero {
                instruction,
                when_zero: self.successor(&edges[0]),
                when_nonzero: self.successor(&edges[1]),
            },
            (10, Detail::None) => Term::ConditionalBranchU64LessThan {
                instruction,
                when_less: self.successor(&edges[0]),
                when_not_less: self.successor(&edges[1]),
            },
            (11, Detail::None) => Term::ConditionalBranchI64LessThan {
                instruction,
                when_less: self.successor(&edges[0]),
                when_not_less: self.successor(&edges[1]),
            },
            (12, Detail::None) => Term::ConditionalBranchU64GreaterOrEqual {
                instruction,
                when_not_less: self.successor(&edges[0]),
                when_less: self.successor(&edges[1]),
            },
            (13, Detail::None) => Term::ConditionalBranchI64GreaterOrEqual {
                instruction,
                when_not_less: self.successor(&edges[0]),
                when_less: self.successor(&edges[1]),
            },
            (14, Detail::None) => Term::ConditionalBranchU64LessOrEqual {
                instruction,
                when_less_or_equal: self.successor(&edges[0]),
                when_greater: self.successor(&edges[1]),
            },
            (15, Detail::None) => Term::ConditionalBranchU64GreaterThan {
                instruction,
                when_greater: self.successor(&edges[0]),
                when_less_or_equal: self.successor(&edges[1]),
            },
            (16, Detail::Edge(psi_return_edge)) => Term::Return {
                instruction,
                psi_return_edge,
            },
            (17, Detail::Edge(psi_return_edge)) => Term::TailCall {
                instruction,
                psi_return_edge,
            },

            (invalid, _) => panic!("inconsistent terminator {invalid}"),
        };
        let start = row.inst_start as usize;
        SelectedBlock {
            id: SelectedBlockId(row.id),
            origin: meta.origin,
            instructions: self.instructions[start..start + row.inst_len as usize]
                .iter()
                .map(|row| self.instruction(row))
                .collect(),
            terminator,
        }
    }
}

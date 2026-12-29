//! Function-local selected instruction storage. The terminator instruction
//! follows the ordinary instructions of its block in the same column.
use crate::*;
use register_model::{
    RegisterClassId, RegisterConstraintKey, RegisterOperandAccess, RegisterViewId,
};
use semantic_vocabulary::{BlockId, EdgeId, OperationId};
use std::sync::Arc;
mod control;
mod flags;
mod kinds;
#[cfg(test)]
pub(crate) mod tests;
use control::{SuccMeta, TermMeta};
pub use flags::FunctionOptFlags;
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelOperand {
    pub vreg: u32,
    pub fixed_view: u16,
    pub class_and_flags: u8,
    pub idx_and_tied: u8,
}
const _: () =
    assert!(std::mem::size_of::<SelOperand>() == 8 && !std::mem::needs_drop::<SelOperand>());
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelInst {
    pub id: u32,
    pub op_tag: u16,
    pub constraint_id: u16,
    pub operands_start: u32,
    pub operands_len: u8,
    pub flags: u8,
    pub aux_u16: u16,
    pub payload: u64,
    pub unit_triple_id: u32,
    pub prov_id: u32,
}
const _: () = assert!(std::mem::size_of::<SelInst>() == 32 && !std::mem::needs_drop::<SelInst>());
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelBlock {
    pub id: u32,
    pub inst_start: u32,
    pub inst_len: u32,
    pub term_inst_idx: u32,
    pub succ_start: u32,
    pub origin_payload: u32,
    pub succ_len: u16,
    pub term_tag: u8,
    pub origin_and_flags: u8,
    pub cold_term_idx: u32,
}
const _: () = assert!(std::mem::size_of::<SelBlock>() == 32 && !std::mem::needs_drop::<SelBlock>());
#[repr(C)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SelSucc {
    pub target_block: u32,
    pub source_target: u32,
    pub bindings_start: u32,
    pub bindings_len: u16,
    pub role_and_flags: u16,
    pub psi_edge: u32,
    pub cold_edge_idx: u32,
}
const _: () = assert!(std::mem::size_of::<SelSucc>() == 24 && !std::mem::needs_drop::<SelSucc>());

fn offset(length: usize) -> u32 {
    u32::try_from(length).expect("selected column exceeds u32")
}

fn push<T>(pool: &mut Vec<T>, value: T) -> u32 {
    let index = offset(pool.len());
    pool.push(value);
    index
}

#[derive(Default)]
pub struct SelSlab {
    pub opt_flags: FunctionOptFlags,
    header: Option<(Arc<SelectedFunctionContracts>, SelectedBlockId)>,
    pub blocks: Vec<SelBlock>,
    pub instructions: Vec<SelInst>,
    pub operands: Vec<SelOperand>,
    pub successors: Vec<SelSucc>,
    pub provenances: Vec<SelectedInstructionProvenance>,
    pub unit_triples: Vec<[RegisterUnitList; 3]>,
    pub operand_overflow: Vec<SelectedOperand>,
    pub wide_lengths: Vec<(u32, u32)>,
    pub cold_exact: Vec<SelectedInstructionKind>,
    pub cold_accessors: Vec<SelectedInstructionKind>,
    pub cold_symbols: Vec<SelectedInstructionKind>,
    pub cold_bytes: Vec<[u8; 8]>,
    pub cold_forms: Vec<SelectedInstructionKind>,
    cold_term_meta: Vec<TermMeta>,
    cold_succ_meta: Vec<SuccMeta>,
    pub edge_bindings: Vec<SelectedValueBinding>,
    pub structural_bindings: Vec<SelectedStructuralBinding>,
    pub edge_work: Vec<operation_evidence::provenance::WorkSettlement>,
    pub crash_guards: Vec<terminal_psi::CrashPredicateTerm>,
    pub crash_frontiers: Vec<semantic_vocabulary::ClaimId>,
}
impl SelSlab {
    pub fn retained_bytes(&self) -> usize {
        fn bytes<T>(column: &Vec<T>) -> usize {
            column.capacity() * size_of::<T>()
        }
        bytes(&self.blocks)
            + bytes(&self.instructions)
            + bytes(&self.operands)
            + bytes(&self.successors)
            + bytes(&self.provenances)
            + bytes(&self.unit_triples)
            + bytes(&self.operand_overflow)
            + bytes(&self.wide_lengths)
            + bytes(&self.cold_exact)
            + bytes(&self.cold_accessors)
            + bytes(&self.cold_symbols)
            + bytes(&self.cold_bytes)
            + bytes(&self.cold_forms)
            + bytes(&self.cold_term_meta)
            + bytes(&self.cold_succ_meta)
            + bytes(&self.edge_bindings)
            + bytes(&self.structural_bindings)
            + bytes(&self.edge_work)
            + bytes(&self.crash_guards)
            + bytes(&self.crash_frontiers)
    }

    pub fn clear_retain_capacity(&mut self) {
        self.header = None;
        self.opt_flags = FunctionOptFlags::default();
        self.blocks.clear();
        self.instructions.clear();
        self.operands.clear();
        self.successors.clear();
        self.provenances.clear();
        self.unit_triples.clear();
        self.operand_overflow.clear();
        self.wide_lengths.clear();
        self.cold_exact.clear();
        self.cold_accessors.clear();
        self.cold_symbols.clear();
        self.cold_bytes.clear();
        self.cold_forms.clear();
        self.cold_term_meta.clear();
        self.cold_succ_meta.clear();
        self.edge_bindings.clear();
        self.structural_bindings.clear();
        self.edge_work.clear();
        self.crash_guards.clear();
        self.crash_frontiers.clear();
    }
    pub fn from_selected_function(function: &SelectedFunction) -> Self {
        let mut slab = Self::default();
        slab.fill(function);
        slab
    }
    /// Start an emitted function without requiring an existing selected body.
    pub fn begin(&mut self, contracts: Arc<SelectedFunctionContracts>, entry: SelectedBlockId) {
        self.clear_retain_capacity();
        self.header = Some((contracts, entry));
    }

    pub fn fill(&mut self, function: &SelectedFunction) {
        self.begin(function.contracts.clone(), function.entry_block);
        for block in &function.blocks {
            self.push_block(block);
        }
    }
    pub fn materialize_selected_function(&self) -> SelectedFunction {
        let (contracts, entry_block) = self.header.as_ref().expect("empty selected slab");
        SelectedFunction {
            contracts: contracts.clone(),
            entry_block: *entry_block,
            blocks: self.blocks.iter().map(|row| self.block(row)).collect(),
        }
    }

    // High bit selects a full operand by index. Otherwise the low four bits
    // encode class, bits 4..5 access, bit 6 early clobber. Tie 15 means absent.
    fn encode_operand(&mut self, operand: SelectedOperand) -> SelOperand {
        if operand.operand >= 16
            || operand.tied_to.is_some_and(|tie| tie >= 15)
            || operand.class.0 >= 16
            || operand.fixed_view == Some(RegisterViewId(u16::MAX))
        {
            return SelOperand {
                vreg: push(&mut self.operand_overflow, operand),
                fixed_view: 0,
                class_and_flags: 128,
                idx_and_tied: 0,
            };
        }
        let access = match operand.access {
            RegisterOperandAccess::Use => 0,
            RegisterOperandAccess::Def => 16,
            RegisterOperandAccess::UseDef => 32,
        };
        SelOperand {
            vreg: operand.virtual_register.0,
            fixed_view: operand.fixed_view.map_or(u16::MAX, |view| view.0),
            class_and_flags: operand.class.0 as u8
                | access
                | (u8::from(operand.early_clobber) << 6),
            idx_and_tied: operand.operand as u8 | ((operand.tied_to.unwrap_or(15) as u8) << 4),
        }
    }
    pub fn operand(&self, row: SelOperand) -> SelectedOperand {
        if row.class_and_flags & 128 != 0 {
            return self.operand_overflow[row.vreg as usize];
        }
        let tied = row.idx_and_tied >> 4;
        SelectedOperand {
            virtual_register: VirtualRegisterId(row.vreg),
            operand: u16::from(row.idx_and_tied & 15),
            tied_to: (tied != 15).then_some(u16::from(tied)),
            class: RegisterClassId(u16::from(row.class_and_flags & 15)),
            fixed_view: (row.fixed_view != u16::MAX).then_some(RegisterViewId(row.fixed_view)),
            early_clobber: row.class_and_flags & 64 != 0,
            access: match row.class_and_flags & 48 {
                0 => RegisterOperandAccess::Use,
                16 => RegisterOperandAccess::Def,
                32 => RegisterOperandAccess::UseDef,
                invalid => panic!("invalid operand access {invalid}"),
            },
        }
    }

    pub fn push_instruction(&mut self, instruction: &SelectedInstruction) -> u32 {
        let operands_start = offset(self.operands.len());
        let length = instruction.operands.len();
        if length >= 255 {
            self.wide_lengths.push((operands_start, offset(length)));
        }
        for operand in instruction.operands.as_slice() {
            let row = self.encode_operand(*operand);
            self.operands.push(row);
        }
        let (op_tag, payload) = self.encode_kind(instruction.kind);
        self.opt_flags.observe(&instruction.kind);
        // The family has five stable tags. Split the full u32 variant
        // between constraint_id and aux_u16 without interning or narrowing.
        let constraint = instruction.constraint.variant;
        let units = [
            instruction.implicit_uses,
            instruction.implicit_defs,
            instruction.clobbers,
        ];
        if self.unit_triples.is_empty() {
            self.unit_triples.push([RegisterUnitList::EMPTY; 3]);
        }
        let unit_triple_id = if units == [RegisterUnitList::EMPTY; 3] {
            0
        } else {
            push(&mut self.unit_triples, units)
        };
        let prov_id = push(&mut self.provenances, instruction.provenance.clone());
        push(
            &mut self.instructions,
            SelInst {
                id: instruction.id.0,
                op_tag,
                payload,
                constraint_id: constraint as u16,
                aux_u16: (constraint >> 16) as u16,
                operands_start,
                operands_len: u8::try_from(length).unwrap_or(u8::MAX),
                flags: instruction.constraint.family.tag(),
                unit_triple_id,
                prov_id,
            },
        )
    }
    /// Keep instruction and evidence positions stable. Most rewrites fit the
    /// original span. GVN may replace a one-operand literal with a copy.
    pub fn rewrite_scalar(
        &mut self,
        slot: usize,
        kind: SelectedInstructionKind,
        constraint: Option<RegisterConstraintKey>,
        operands: &[SelectedOperand],
        units: [RegisterUnitList; 3],
    ) {
        let mut row = self.instructions[slot];
        if operands.len() > self.operands_of(&row).len() {
            row.operands_start = offset(self.operands.len());
            for &operand in operands {
                let encoded = self.encode_operand(operand);
                self.operands.push(encoded);
            }
            if operands.len() >= 255 {
                self.wide_lengths
                    .push((row.operands_start, offset(operands.len())));
            }
        } else {
            let start = row.operands_start as usize;
            for (index, &operand) in operands.iter().enumerate() {
                self.operands[start + index] = self.encode_operand(operand);
            }
            if operands.len() >= 255 {
                let wide = self
                    .wide_lengths
                    .binary_search_by_key(&row.operands_start, |pair| pair.0)
                    .expect("wide operand span");
                self.wide_lengths[wide].1 = offset(operands.len());
            }
        }
        row.operands_len = u8::try_from(operands.len()).unwrap_or(u8::MAX);
        if let Some(key) = constraint {
            row.constraint_id = key.variant as u16;
            row.aux_u16 = (key.variant >> 16) as u16;
            row.flags = key.family.tag();
        }
        if self.unit_triples[row.unit_triple_id as usize] != units {
            row.unit_triple_id = if units == [RegisterUnitList::EMPTY; 3] {
                0
            } else {
                push(&mut self.unit_triples, units)
            };
        }
        (row.op_tag, row.payload) = self.encode_kind(kind);
        self.opt_flags.observe(&kind);
        self.instructions[slot] = row;
    }

    pub fn operands_of(&self, row: &SelInst) -> &[SelOperand] {
        let length = if row.operands_len == 255 {
            let index = self
                .wide_lengths
                .binary_search_by_key(&row.operands_start, |pair| pair.0)
                .expect("missing wide instruction length");
            self.wide_lengths[index].1 as usize
        } else {
            usize::from(row.operands_len)
        };
        let start = row.operands_start as usize;
        &self.operands[start..start + length]
    }
    pub fn instruction(&self, row: &SelInst) -> SelectedInstruction {
        let [implicit_uses, implicit_defs, clobbers] =
            self.unit_triples[row.unit_triple_id as usize];
        let variant = u32::from(row.constraint_id) | (u32::from(row.aux_u16) << 16);
        SelectedInstruction {
            id: SelectedInstructionId(row.id),
            kind: self.kind(row),
            constraint: match row.flags {
                0 => RegisterConstraintKey::call(variant),
                1 => RegisterConstraintKey::ret(variant),
                2 => RegisterConstraintKey::system_call(variant),
                3 => RegisterConstraintKey::inline_assembly(variant),
                4 => RegisterConstraintKey::instruction(variant),
                invalid => panic!("invalid register constraint family {invalid}"),
            },
            operands: self
                .operands_of(row)
                .iter()
                .map(|operand| self.operand(*operand))
                .collect(),
            implicit_uses,
            implicit_defs,
            clobbers,
            provenance: self.provenances[row.prov_id as usize].clone(),
        }
    }
}

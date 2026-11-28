//! Read the local edges of one assembly machine. Register names have already
//! resolved to slots. Only writes in the reached instruction stream initialize them.
use super::contracts::{ClauseScope, ResultTerm};
use super::{Program, Slot, refuse_at};
use crate::body::{ArmGuard, Expression, ExpressionKind, Statement, Target, ValueType};
use crate::source_state::expression::ExpressionNode;
use crate::source_state::statement::{
    AssemblyControlFlow, AssemblyControlPoint, AssemblyExit, AssemblyFactKind, StatementNode,
};
use crate::{SourceOrigin, Unserved, reject};
use language_core::core_vocabulary::CoreVocabulary;
use language_core::inline_assembly::{
    AsmCatalogEntry, AsmRegisterOperation, AsmRegisterView, asm_catalog_entry, scratch_register,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use semantic_vocabulary::{MachineId, ValueId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

impl Program<'_> {
    fn assembly_port_write(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &crate::source_state::statement::TableCall,
    ) -> Checked<Statement> {
        let typed = self.typed;
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let inputs = typed.statement_table.expression_handles(call.arguments);
        let [port, byte] = inputs else {
            return Err(unsupported("port write without its port and byte"));
        };
        let mut operand = |input, carrier: language_core::inline_assembly::AsmRegisterCarrier| {
            let integer = IntegerType::new(IntegerSign::Unsigned, carrier.bits())
                .expect("catalog port operand has a fixed width");
            let scalar = ScalarType::Integer(integer);
            let expression = self.expression(id, slots, input, Some(ValueType::plain(scalar)))?;
            if expression.result.and_then(ValueType::scalar) != Some(scalar) {
                return Err(reject(
                    id,
                    expression.source,
                    "port write operand must have its exact catalog integer width",
                ));
            }
            Ok(expression)
        };
        let [port_type, byte_type] = AsmRegisterOperation::PortWrite.input_carriers() else {
            unreachable!("port-write catalog shape")
        };
        let port = operand(*port, *port_type)?;
        let byte = operand(*byte, *byte_type)?;
        let mut providers = typed
            .traits()
            .into_iter()
            .filter(|t| typed.core_vocabulary(t.symbol) == Some(CoreVocabulary::PortIoService));
        let owner = providers.next().ok_or_else(|| {
            unsupported("port write requires the canonical PortIo service in scope")
        })?;
        if providers.next().is_some() {
            return Err(unsupported(
                "port write has ambiguous canonical PortIo service identities",
            ));
        }
        let source_service = typed
            .service_reaches
            .id_for_symbol(owner.symbol)
            .ok_or_else(|| unsupported("port write has no applied PortIo service"))?;
        let source = SourceOrigin::of(call.source_span);
        if let Some(ceiling) =
            crate::publication::reach::written_ceiling(typed, id, self.machine_symbol(id)?)?
            && !ceiling.contains(&source_service)
        {
            return Err(reject(
                id,
                source,
                "port write reaches PortIo outside this machine's authored service ceiling",
            ));
        }
        let service = self.declared_service(id, owner)?;
        Ok(Statement::PortWrite {
            port,
            byte,
            source_service,
            service,
            source,
        })
    }

    pub(super) fn assembly_machine(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        slots: &[Slot],
        graph: &AssemblyControlFlow,
        statements: &[StatementNode],
        result: Option<ValueType>,
    ) -> Checked<(Vec<Statement>, bool)> {
        let typed = self.typed;
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let mut registers = Vec::new();
        for (position, operand) in graph
            .scratch
            .iter()
            .enumerate()
            .filter(|(_, value)| value.is_valid())
        {
            let view = AsmRegisterView::from_scratch_slot(position).ok_or_else(|| {
                unsupported("unmodeled working register at a checked assembly return")
            })?;
            let ExpressionNode::Name(path) = self.node(id, *operand)? else {
                return Err(unsupported("assembly register has no resolved slot"));
            };
            registers.push((self.slot_of(id, slots, path)?, view));
        }
        let mut initialized = Vec::new();
        let blocks = typed.statement_table.assembly_blocks(graph.blocks);
        let default_site = self
            .typed
            .symbols
            .symbol_provenance_source_span(owner)
            .map(SourceOrigin::of)
            .unwrap_or(SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent));
        let mut body = Vec::new();
        for (index, block) in blocks.iter().enumerate() {
            let start = block.start as usize;
            let local = statements
                .get(start..)
                .and_then(|tail| tail.get(..block.count as usize))
                .ok_or_else(|| unsupported("assembly block outside its instruction stream"))?;
            let Some((StatementNode::Assembly(AssemblyControlPoint::Label(label)), local)) =
                local.split_first()
            else {
                return Err(unsupported("assembly block has no local entry"));
            };
            if *label != graph.blocks.handle_at(index as u32) {
                return Err(unsupported("assembly block names another entry"));
            }
            let facts = local.iter().take_while(|row| matches!(row, StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Requires)).count();
            if index != 0 {
                // Put the initialized formals first so their ordinals are exactly the
                // parameter list used by the eventual physical edge. Keep the other
                // names in scope to diagnose an actual uninitialized register read.
                let working = initialized.iter().copied().chain(
                    registers
                        .iter()
                        .map(|(position, _)| *position)
                        .filter(|position| !initialized.contains(position)),
                );
                let available = working
                    .map(|position: usize| slots[position].clone())
                    .collect::<Vec<_>>();
                let values = (0..available.len())
                    .map(|n| ValueId::new(n as u64 + 1))
                    .collect::<Vec<_>>();
                let scope = ClauseScope {
                    slots: &available,
                    values: &values,
                    bound: &[],
                    owner,
                    result: ResultTerm::Absent(
                        "a block precondition cannot name the machine result",
                    ),
                    subject: None,
                    formal_fields: false,
                    logical: None,
                };
                let mut requires = Vec::new();
                let mut source = default_site;
                for row in &local[..facts] {
                    let StatementNode::AssemblyFact(fact) = row else {
                        unreachable!()
                    };
                    let fact = typed.proof_facts.get(fact.fact);
                    let expression = self.fact(id, fact)?;
                    source = SourceOrigin::of(typed.expression_table.source_span(expression));
                    let predicate = self.clause(id, &scope, expression)?;
                    let mut initialized_operands = true;
                    let complete = predicate.visit_value_ids(|value| {
                        initialized_operands &= values[..initialized.len()].contains(&Some(value))
                    });
                    if !complete || !initialized_operands {
                        return Err(reject(
                            id,
                            source,
                            "assembly block entry requires an initialized register on its incoming edge",
                        ));
                    }
                    requires.push(predicate);
                }
                body.push(Statement::AssemblyAdjacent {
                    slots: initialized
                        .iter()
                        .map(|slot| {
                            let view = registers
                                .iter()
                                .find(|(position, _)| position == slot)
                                .expect("every initialized slot has a register view")
                                .1;
                            (*slot, view)
                        })
                        .collect(),
                    requires,
                    label: block.label.as_str().to_owned(),
                    source,
                });
            } else if facts > 0 {
                return Err(unsupported(
                    "assembly entry requires an established incoming register state",
                ));
            }
            for row in &local[facts..] {
                if let StatementNode::Call(call) = row
                    && AsmRegisterOperation::from_intrinsic_name(call.target.as_str())
                        == Some(AsmRegisterOperation::PortWrite)
                {
                    body.push(self.assembly_port_write(id, slots, call)?);
                    let Some(AsmCatalogEntry::Contract(instruction)) = asm_catalog_entry("out")
                    else {
                        return Err(unsupported("port write without an instruction contract"));
                    };
                    // A hidden source register must not retain a value the instruction overwrote.
                    for &(slot, view) in &registers {
                        let (_, _, parent) =
                            scratch_register(view.name()).expect("modeled register view");
                        if initialized.contains(&slot) && instruction.clobbers.contains(&parent) {
                            initialized.retain(|live| *live != slot);
                            body.push(Statement::AssemblyRegister { slot });
                        }
                    }
                    continue;
                }
                let StatementNode::Assignment(assignment) = row else {
                    return Err(unsupported(
                        "assembly instruction or block guarantee without checked semantics",
                    ));
                };
                let statement = self.assignment(id, slots, assignment)?;
                let Statement::Bind { slot, value } = &statement else {
                    return Err(unsupported(
                        "assembly move into storage without a checked placement",
                    ));
                };
                if !registers.iter().any(|(working, _)| working == slot) {
                    return Err(unsupported(
                        "assembly move without a modeled register destination",
                    ));
                }
                match value.kind {
                    ExpressionKind::Integer(_) => {}
                    ExpressionKind::Slot(from) if initialized.contains(&from) => {}
                    ExpressionKind::Slot(from)
                        if registers.iter().any(|(slot, _)| *slot == from) =>
                    {
                        return Err(reject(
                            id,
                            value.source,
                            "assembly reads a register before an instruction or entry binding initialized it",
                        ));
                    }
                    ExpressionKind::Slot(_) => {
                        return Err(unsupported(
                            "moving an input into a working register needs a checked entry placement",
                        ));
                    }
                    _ => {
                        return Err(unsupported(
                            "assembly move without an established scalar operand",
                        ));
                    }
                }
                if !initialized.contains(slot) {
                    initialized.push(*slot);
                }
                body.push(statement);
            }
            match block.exit {
                AssemblyExit::Adjacent if index + 1 < blocks.len() => {}
                AssemblyExit::Fallthrough if index + 1 == blocks.len() => {
                    return Ok((body, false));
                }
                AssemblyExit::Return if index + 1 == blocks.len() => {
                    let [slot] = initialized.as_slice() else {
                        return Err(reject(
                            id,
                            default_site,
                            "checked assembly return needs one initialized scalar register for its result",
                        ));
                    };
                    let view = registers
                        .iter()
                        .find(|(position, _)| position == slot)
                        .unwrap()
                        .1;
                    let value_type = slots[*slot].value_type;
                    if !self.agrees(Some(value_type), result) {
                        return Err(reject(
                            id,
                            default_site,
                            "the initialized register's scalar type does not agree with the assembly machine's declared result",
                        ));
                    }
                    let value = Expression {
                        call_context: None,
                        kind: ExpressionKind::Slot(*slot),
                        result,
                        source: default_site,
                    };
                    body.push(Statement::Arm {
                        guard: ArmGuard::Always,
                        target: Target::AssemblyReturn(view, value),
                        source: default_site,
                    });
                    return Ok((body, true));
                }
                _ => {
                    return Err(unsupported(
                        "assembly machine needs a checked local successor or return",
                    ));
                }
            }
        }
        Err(unsupported("assembly instruction stream has no exit"))
    }
}

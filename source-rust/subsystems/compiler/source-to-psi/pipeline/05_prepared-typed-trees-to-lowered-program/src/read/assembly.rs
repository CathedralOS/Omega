//! Read the local edges of one assembly machine. Register names have already
//! resolved to slots. Only writes in the reached instruction stream initialize them.
use super::contracts::{ClauseScope, ResultTerm};
use super::{Program, Slot, refuse_at};
use crate::body::{ArmGuard, Expression, ExpressionKind, Statement, Target, ValueType};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use crate::source_state::statement::{
    AssemblyControlFlow, AssemblyControlPoint, AssemblyExit, AssemblyFactKind, StatementNode,
    TableCall,
};
use crate::{SourceOrigin, Unserved, reject};
use language_core::core_vocabulary::CoreVocabulary;
use language_core::inline_assembly::{
    AsmAuthorityRequirement, AsmCatalogEntry, AsmGlobalDescriptorTableOperation,
    AsmInstructionContract, AsmRegisterOperation, AsmRegisterView, asm_catalog_entry,
    asm_intrinsic_mnemonic, scratch_register,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use semantic_vocabulary::{MachineId, ServiceId, ServiceReachId, ValueId};
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

impl Program<'_> {
    fn asm_intrinsic_name<'a>(
        &self,
        target_symbol: SymbolHandle,
        spelling: &'a str,
    ) -> Option<&'a str> {
        if spelling.starts_with("asm#") {
            return Some(spelling);
        }
        if target_symbol.is_valid()
            && let Some(builtin) = self
                .typed
                .symbols
                .builtin_function_for_symbol(target_symbol)
            && builtin.name().starts_with("asm#")
        {
            return Some(builtin.name());
        }
        None
    }

    fn resolve_assembly_service(
        &mut self,
        id: MachineId,
        authority: AsmAuthorityRequirement,
        source: SourceOrigin,
    ) -> Checked<(Option<ServiceReachId>, Option<ServiceId>)> {
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let (vocabulary, label) = match authority {
            AsmAuthorityRequirement::None => return Ok((None, None)),
            AsmAuthorityRequirement::PortIo => (CoreVocabulary::PortIoService, "PortIo"),
            AsmAuthorityRequirement::MachineOwner => {
                (CoreVocabulary::MachineControlService, "MachineControl")
            }
            AsmAuthorityRequirement::IdtControl => {
                return Err(unsupported(
                    "assembly instruction requires interrupt-table control outside checked lowering",
                ));
            }
        };
        let typed = self.typed;
        let mut providers = typed
            .traits()
            .into_iter()
            .filter(|t| typed.core_vocabulary(t.symbol) == Some(vocabulary));
        let owner = providers.next().ok_or_else(|| {
            unsupported(match vocabulary {
                CoreVocabulary::PortIoService => {
                    "assembly operation requires the canonical PortIo service in scope"
                }
                _ => "assembly operation requires the canonical MachineControl service in scope",
            })
        })?;
        if providers.next().is_some() {
            return Err(unsupported(
                "assembly operation has ambiguous canonical service identities",
            ));
        }
        let source_service = typed
            .service_reaches
            .id_for_symbol(owner.symbol)
            .ok_or_else(|| unsupported("assembly operation has no applied service identity"))?;
        if let Some(ceiling) =
            crate::publication::reach::written_ceiling(typed, id, self.machine_symbol(id)?)?
            && !ceiling.contains(&source_service)
        {
            return Err(reject(
                id,
                source,
                format!(
                    "assembly operation reaches {label} outside this machine's authored service ceiling"
                ),
            ));
        }
        let service = self.declared_service(id, owner)?;
        Ok((Some(source_service), Some(service)))
    }

    fn assembly_register_operation(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        name: &str,
        operation: AsmRegisterOperation,
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(
        Vec<Expression>,
        Option<ServiceReachId>,
        Option<ServiceId>,
        AsmInstructionContract,
    )> {
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        if !operation.is_admitted() {
            return Err(unsupported(
                "assembly register operation is not admitted by the catalog",
            ));
        }
        let Some(mnemonic) = asm_intrinsic_mnemonic(name) else {
            return Err(unsupported("assembly intrinsic has no catalog mnemonic"));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            return Err(unsupported(
                "assembly register operation without an instruction contract",
            ));
        };
        let expected_carriers = operation.input_carriers();
        if raw_inputs.len() != expected_carriers.len() {
            return Err(unsupported(
                "assembly register operation operand count disagrees with its catalog signature",
            ));
        }
        let mut inputs = Vec::with_capacity(expected_carriers.len());
        for (&input, &carrier) in raw_inputs.iter().zip(expected_carriers) {
            let integer = IntegerType::new(IntegerSign::Unsigned, carrier.bits())
                .expect("catalog register operand has a fixed width");
            let scalar = ScalarType::Integer(integer);
            let expression = self.expression(id, slots, input, Some(ValueType::plain(scalar)))?;
            if expression.result.and_then(ValueType::scalar) != Some(scalar) {
                return Err(reject(
                    id,
                    expression.source,
                    "assembly register operand must have its exact catalog integer width",
                ));
            }
            inputs.push(expression);
        }
        let (source_service, service) =
            self.resolve_assembly_service(id, contract.required_authority, source)?;
        if service.is_some() != operation.requires_service_authority() {
            return Err(unsupported(
                "assembly register operation disagrees with its catalog service authority",
            ));
        }
        Ok((inputs, source_service, service, contract))
    }

    fn assembly_global_descriptor_table(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        operation: AsmGlobalDescriptorTableOperation,
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(Statement, &'static [&'static str])> {
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let [operand_handle] = raw_inputs else {
            return Err(unsupported(
                "descriptor-table instruction requires one borrowed 10-byte buffer",
            ));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(operation.mnemonic())
        else {
            return Err(unsupported(
                "descriptor-table instruction without an instruction contract",
            ));
        };
        let ExpressionNode::Borrow(borrow) = self.node(id, *operand_handle)? else {
            return Err(unsupported(
                "descriptor-table instruction requires an explicit byte-array borrow",
            ));
        };
        let writes = operation.writes_operand();
        let access_ok = if writes {
            matches!(
                borrow.access,
                language_core::ReferenceAccess::Mutable | language_core::ReferenceAccess::WriteOnly
            )
        } else {
            matches!(
                borrow.access,
                language_core::ReferenceAccess::Shared | language_core::ReferenceAccess::Mutable
            )
        };
        if !access_ok {
            return Err(reject(
                id,
                source,
                "descriptor-table instruction borrow does not match its read/write access",
            ));
        }
        let operand = self.expression(id, slots, borrow.target, None)?;
        let Some(ValueType::Record(record, qualification, _)) = operand.result else {
            return Err(reject(
                id,
                operand.source,
                "descriptor-table operand must be a `[u8; 10]` byte array",
            ));
        };
        if !qualification.domains.is_empty() || qualification.policy.is_some() {
            return Err(unsupported(
                "descriptor-table operand cannot carry a domain qualification",
            ));
        }
        let valid_array = match self.data_type(id, record)?.shape {
            crate::StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Literal(10),
            } if qualification.domains.is_empty() && qualification.policy.is_none() => matches!(
                self.data_type(id, element)?.shape,
                crate::StorageShape::PrimitiveScalar {
                    scalar_type: ScalarType::Integer(integer),
                    qualification: element_qualification,
                } if element_qualification.domains.is_empty()
                    && element_qualification.policy.is_none()
                    && !integer.is_address()
                    && integer.sign() == IntegerSign::Unsigned
                    && integer.bits() == Some(8)
            ),
            _ => false,
        };
        if !valid_array {
            return Err(reject(
                id,
                operand.source,
                "descriptor-table operand must be a `[u8; 10]` byte array",
            ));
        }
        let Some(root) = super::storage_path::root_slot(id, &operand, &self.captures)? else {
            return Err(unsupported(
                "descriptor-table operand has no addressable storage root",
            ));
        };
        if slots[root].erased {
            return Err(unsupported(
                "descriptor-table operand borrows erased storage",
            ));
        }
        if writes
            && slots[root].borrowed != Some(language_core::ReferenceAccess::Mutable)
            && slots[root].borrowed != Some(language_core::ReferenceAccess::WriteOnly)
            && !(slots[root].borrowed.is_none() && slots[root].assignable)
        {
            return Err(reject(
                id,
                operand.source,
                "descriptor-table store requires mutable or write-only backing",
            ));
        }
        let (Some(source_service), Some(service)) =
            self.resolve_assembly_service(id, contract.required_authority, source)?
        else {
            return Err(unsupported(
                "descriptor-table instruction requires MachineControl authority",
            ));
        };
        Ok((
            Statement::GlobalDescriptorTable {
                operation,
                operand,
                access: borrow.access,
                source_service,
                service,
                source,
            },
            contract.clobbers,
        ))
    }

    pub(super) fn assembly_call_statement(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCall,
    ) -> Checked<Option<(Statement, &'static [&'static str])>> {
        let Some(name) = self.asm_intrinsic_name(call.target_symbol, call.target.as_str()) else {
            return Ok(None);
        };
        let raw_inputs = self
            .typed
            .statement_table
            .expression_handles(call.arguments);
        let source = SourceOrigin::of(call.source_span);
        if let Some(operation) = AsmRegisterOperation::from_intrinsic_name(name)
            && !operation.produces_value()
        {
            let (inputs, source_service, service, contract) =
                self.assembly_register_operation(id, slots, name, operation, raw_inputs, source)?;
            return Ok(Some((
                Statement::RegisterAccess {
                    operation,
                    inputs,
                    source_service,
                    service,
                    source,
                },
                contract.clobbers,
            )));
        }
        let gdt = match name {
            "asm#sgdt" => Some(AsmGlobalDescriptorTableOperation::Store),
            "asm#lgdt" => Some(AsmGlobalDescriptorTableOperation::Load),
            _ => None,
        };
        if let Some(operation) = gdt {
            return self
                .assembly_global_descriptor_table(id, slots, operation, raw_inputs, source)
                .map(Some);
        }
        Ok(None)
    }

    pub(super) fn assembly_call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        let Some(name) = self.asm_intrinsic_name(call.target_symbol, call.target.as_str()) else {
            return Ok(None);
        };
        let Some(operation) = AsmRegisterOperation::from_intrinsic_name(name) else {
            return Ok(None);
        };
        let Some(result_carrier) = operation.result_carrier() else {
            return Ok(None);
        };
        let raw_inputs = self
            .typed
            .expression_table
            .expression_handles(call.arguments);
        let (inputs, source_service, service, _) =
            self.assembly_register_operation(id, slots, name, operation, raw_inputs, source)?;
        let scalar = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, result_carrier.bits())
                .expect("catalog register result has a fixed width"),
        );
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::RegisterAccess {
                operation,
                inputs,
                source_service,
                service,
            },
            result: Some(ValueType::plain(scalar)),
            source,
        }))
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
                    && let Some((statement, clobbers)) =
                        self.assembly_call_statement(id, slots, call)?
                {
                    body.push(statement);
                    // A hidden source register must not retain a value the instruction overwrote.
                    for &(slot, view) in &registers {
                        let (_, _, parent) =
                            scratch_register(view.name()).expect("modeled register view");
                        if initialized.contains(&slot) && clobbers.contains(&parent) {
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
                if let ExpressionNode::Call(call) = self.node(id, assignment.value)?
                    && let Some(name) =
                        self.asm_intrinsic_name(call.target_symbol, call.target.as_str())
                    && AsmRegisterOperation::from_intrinsic_name(name)
                        .is_some_and(AsmRegisterOperation::produces_value)
                {
                    let statement = self.assignment(id, slots, assignment)?;
                    if let Statement::Bind { slot, .. } = &statement
                        && registers.iter().any(|(working, _)| working == slot)
                        && !initialized.contains(slot)
                    {
                        initialized.push(*slot);
                    }
                    body.push(statement);
                    if let Some(mnemonic) = asm_intrinsic_mnemonic(name)
                        && let Some(AsmCatalogEntry::Contract(contract)) =
                            asm_catalog_entry(mnemonic)
                    {
                        for &(slot, view) in &registers {
                            let (_, _, parent) =
                                scratch_register(view.name()).expect("modeled register view");
                            if initialized.contains(&slot) && contract.clobbers.contains(&parent) {
                                initialized.retain(|live| *live != slot);
                                body.push(Statement::AssemblyRegister { slot });
                            }
                        }
                    }
                    continue;
                }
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

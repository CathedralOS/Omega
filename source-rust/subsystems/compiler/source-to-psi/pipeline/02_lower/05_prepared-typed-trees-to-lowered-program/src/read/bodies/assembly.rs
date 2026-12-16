//! Read the local edges of one assembly machine. Register names have already
//! resolved to slots. Only writes in the reached instruction stream initialize them.
use crate::body::{
    ArmGuard, AssemblyGraphBlock, AssemblyGraphExit, Expression, ExpressionKind, Statement, Target,
    ValueType,
};
use crate::read::contracts::{ClauseScope, ResultTerm};
use crate::read::{Program, Slot, refuse_at};
use crate::source_state::expression::{ExpressionHandle, ExpressionNode, TableCallExpression};
use crate::source_state::statement::{
    AssemblyControlFlow, AssemblyControlPoint, AssemblyExit, AssemblyFactKind, StatementNode,
    TableCall,
};
use crate::{SourceOrigin, Unserved, reject};
use language_core::core_vocabulary::CoreVocabulary;
use language_core::inline_assembly::{
    ASM_ZERO_FLAG_SLOT, AsmAuthorityRequirement, AsmCatalogEntry, AsmFxStateOperation,
    AsmGlobalDescriptorTableOperation, AsmInstructionContract, AsmPrivilegeExitKind,
    AsmRegisterOperation, AsmRegisterView, AssemblyHardwareEntry, asm_catalog_entry,
    asm_intrinsic_mnemonic, scratch_register,
};
use semantic_vocabulary::{IntegerSign, IntegerType, ScalarType};
use semantic_vocabulary::{MachineId, ServiceId, ServiceReachId, ValueId};
use symbols::{SymbolHandle, SymbolKind};
use terminal_check_tables::{Checked, Construct, Refusal, RefusalReason, RefusalSite};

fn foreign(id: MachineId, detail: impl Into<String>) -> Refusal {
    Refusal {
        reason: RefusalReason::ForeignIdentity,
        site: RefusalSite::Machine(id, Construct::Machine),
        source_span: None,
        detail: detail.into(),
        obligation: None,
    }
}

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

    fn resolve_service_vocabulary(
        &mut self,
        id: MachineId,
        vocabulary: CoreVocabulary,
        label: &'static str,
        source: SourceOrigin,
    ) -> Checked<(ServiceReachId, ServiceId)> {
        let typed = self.typed;
        let machine_symbol = self.machine_symbol(id)?;
        let machine_scope = typed
            .symbols
            .symbol_provenance_source_span(machine_symbol)
            .or_else(|| typed.symbols.symbol_source_span(machine_symbol))
            .and_then(|span| typed.symbols.source_file(span))
            .map(|file| file.dependency_scope);
        let mut providers = typed.traits().into_iter().filter(|t| {
            typed.core_vocabulary(t.symbol) == Some(vocabulary)
                && machine_scope.is_none_or(|scope| {
                    typed
                        .symbols
                        .symbol_source_span(t.symbol)
                        .and_then(|span| typed.symbols.source_file(span))
                        .is_some_and(|file| file.dependency_scope == scope)
                })
        });
        let owner = providers.next().ok_or_else(|| {
            reject(
                id,
                source,
                match vocabulary {
                    CoreVocabulary::PortIoService => {
                        "assembly operation requires the canonical PortIo service in scope"
                    }
                    CoreVocabulary::InterruptControlService => {
                        "assembly operation requires the canonical InterruptControl service in scope"
                    }
                    _ => "assembly operation requires the canonical MachineControl service in scope",
                },
            )
        })?;
        if providers.next().is_some() {
            return Err(foreign(
                id,
                "assembly operation has ambiguous canonical service identities",
            ));
        }
        let source_service = typed
            .service_reaches
            .id_for_symbol(owner.symbol)
            .ok_or_else(|| foreign(id, "assembly operation has no applied service identity"))?;
        if let Some(ceiling) =
            crate::publication::reach::written_ceiling(typed, id, machine_symbol)?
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
        Ok((source_service, service))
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
            AsmAuthorityRequirement::MachineAndInterruptControl => {
                return Err(unsupported(
                    "assembly instruction requires both MachineControl and InterruptControl",
                ));
            }
            AsmAuthorityRequirement::IdtControl => {
                return Err(unsupported(
                    "assembly instruction requires interrupt-table control outside checked lowering",
                ));
            }
        };
        let (source_service, service) =
            self.resolve_service_vocabulary(id, vocabulary, label, source)?;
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
        if !operation.is_admitted() {
            return Err(foreign(
                id,
                "assembly register operation is not admitted by the catalog",
            ));
        }
        let Some(mnemonic) = asm_intrinsic_mnemonic(name) else {
            return Err(foreign(id, "assembly intrinsic has no catalog mnemonic"));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(mnemonic) else {
            return Err(foreign(
                id,
                "assembly register operation without an instruction contract",
            ));
        };
        let expected_carriers = operation.input_carriers();
        if raw_inputs.len() != expected_carriers.len() {
            return Err(reject(
                id,
                source,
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
            return Err(foreign(
                id,
                "assembly register operation disagrees with its catalog service authority",
            ));
        }
        Ok((inputs, source_service, service, contract))
    }

    /// Lower `wrmsr index, entry_stub` when the second operand names a closed
    /// executable machine declaration rather than a numeric `u64` value, keeping
    /// the entry-stub identity sealed without exposing a numeric code address.
    fn assembly_sealed_msr_entry_write(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        index_handle: ExpressionHandle,
        value_handle: ExpressionHandle,
        source: SourceOrigin,
    ) -> Checked<Option<(Statement, &'static [&'static str])>> {
        let ExpressionNode::Name(path) = self.node(id, value_handle)? else {
            return Ok(None);
        };
        if !path.symbol.is_valid() {
            return Ok(None);
        }
        let kind = self.typed.symbols.get(path.symbol).kind;
        match kind {
            SymbolKind::Machine | SymbolKind::State => {}
            SymbolKind::Data
            | SymbolKind::Trait
            | SymbolKind::Proposition
            | SymbolKind::MathematicalDefinition
            | SymbolKind::Conformance => {
                return Err(reject(
                    id,
                    source,
                    "wrmsr sealed entry-stub operand must name a closed executable machine, not a data or proof-only declaration",
                ));
            }
            _ => return Ok(None),
        }
        if path.static_application.is_valid() {
            return Err(reject(
                id,
                source,
                "wrmsr sealed entry-stub operand requires a closed executable machine",
            ));
        }
        let Some(machine_decl) = self.typed.machine_by_own_or_state_symbol(path.symbol) else {
            return Err(reject(
                id,
                source,
                "wrmsr sealed entry-stub operand must name a closed executable machine",
            ));
        };
        if machine_decl.has_specialization_parameters() {
            return Err(reject(
                id,
                source,
                "wrmsr sealed entry-stub operand requires a closed non-generic executable machine",
            ));
        }
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry("wrmsr") else {
            return Err(foreign(
                id,
                "assembly register operation without an instruction contract",
            ));
        };
        let u32_scalar = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 32).expect("u32 is a valid carrier"),
        );
        let index = self.expression(id, slots, index_handle, Some(ValueType::plain(u32_scalar)))?;
        if index.result.and_then(ValueType::scalar) != Some(u32_scalar) {
            return Err(reject(
                id,
                index.source,
                "wrmsr MSR index operand must have exact type `u32`",
            ));
        }
        let target_symbol = self.call_target_symbol(id, path.symbol)?;
        self.visible_to(id, target_symbol)?;
        let target = self.machine(target_symbol)?;
        let (source_service, service) =
            self.resolve_assembly_service(id, contract.required_authority, source)?;
        if service.is_none() {
            return Err(foreign(
                id,
                "wrmsr sealed entry write disagrees with its catalog service authority",
            ));
        }
        Ok(Some((
            Statement::RegisterAccess {
                operation: AsmRegisterOperation::ModelSpecificEntryWrite,
                inputs: vec![index],
                entry_target: Some(target),
                source_service,
                service,
                source,
            },
            contract.clobbers,
        )))
    }

    fn assembly_global_descriptor_table(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        operation: AsmGlobalDescriptorTableOperation,
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(Statement, &'static [&'static str])> {
        let [operand_handle] = raw_inputs else {
            return Err(reject(
                id,
                source,
                "descriptor-table instruction requires one borrowed 10-byte buffer",
            ));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(operation.mnemonic())
        else {
            return Err(foreign(
                id,
                "descriptor-table instruction without an instruction contract",
            ));
        };
        let ExpressionNode::Borrow(borrow) = self.node(id, *operand_handle)? else {
            return Err(reject(
                id,
                source,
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
            return Err(reject(
                id,
                operand.source,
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
        let Some(root) = crate::read::storage_path::root_slot(id, &operand, &self.captures)? else {
            return Err(reject(
                id,
                operand.source,
                "descriptor-table operand has no addressable storage root",
            ));
        };
        if slots[root].erased {
            return Err(reject(
                id,
                operand.source,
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
            return Err(foreign(
                id,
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

    fn assembly_fx_state(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        operation: AsmFxStateOperation,
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(Statement, &'static [&'static str])> {
        let [operand_handle] = raw_inputs else {
            return Err(reject(
                id,
                source,
                "fxsave64/fxrstor64 requires one borrowed 512-byte buffer",
            ));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(operation.mnemonic())
        else {
            return Err(foreign(
                id,
                "fxsave64/fxrstor64 without an instruction contract",
            ));
        };
        let writes = operation.writes_operand();
        let (operand, access) = self.read_descriptor_array_argument(
            id,
            slots,
            *operand_handle,
            8,
            512,
            writes,
            "fxsave64/fxrstor64 buffer",
            source,
        )?;
        Ok((
            Statement::FxState {
                operation,
                operand,
                access,
                source,
            },
            contract.clobbers,
        ))
    }

    fn assembly_privilege_exit(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        kind: AsmPrivilegeExitKind,
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(Statement, &'static [&'static str])> {
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry(kind.mnemonic()) else {
            return Err(foreign(
                id,
                "privilege exit without an instruction contract",
            ));
        };
        let (source_machine_control, machine_control) = self.resolve_service_vocabulary(
            id,
            CoreVocabulary::MachineControlService,
            "MachineControl",
            source,
        )?;
        let (source_interrupt_control, interrupt_control) = self.resolve_service_vocabulary(
            id,
            CoreVocabulary::InterruptControlService,
            "InterruptControl",
            source,
        )?;
        let u64_scalar = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 64).expect("u64 is a valid carrier"),
        );
        let read_u64_operands = |this: &mut Self,
                                 handles: &[ExpressionHandle]|
         -> Checked<Vec<Expression>> {
            let mut operands = Vec::with_capacity(handles.len());
            for &input in handles {
                let expr = this.expression(id, slots, input, Some(ValueType::plain(u64_scalar)))?;
                if expr.result.and_then(ValueType::scalar) != Some(u64_scalar) {
                    return Err(reject(
                        id,
                        expr.source,
                        "privilege-exit operand must have exact type `u64`",
                    ));
                }
                operands.push(expr);
            }
            Ok(operands)
        };
        let (kind, operands, frame, restored_registers) = match (kind, raw_inputs.len()) {
            (AsmPrivilegeExitKind::InterruptReturn, 1) => {
                let (frame_expr, access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    raw_inputs[0],
                    64,
                    5,
                    false,
                    "iretq hardware frame",
                    source,
                )?;
                (
                    AsmPrivilegeExitKind::InterruptReturn,
                    Vec::new(),
                    Some((frame_expr, access)),
                    None,
                )
            }
            (AsmPrivilegeExitKind::InterruptReturn, 2) => {
                let (frame_expr, frame_access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    raw_inputs[0],
                    64,
                    5,
                    false,
                    "iretq hardware frame",
                    source,
                )?;
                let (regs_expr, regs_access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    raw_inputs[1],
                    64,
                    15,
                    false,
                    "iretq restored register block",
                    source,
                )?;
                (
                    AsmPrivilegeExitKind::InterruptReturnFullContext,
                    Vec::new(),
                    Some((frame_expr, frame_access)),
                    Some((regs_expr, regs_access)),
                )
            }
            (AsmPrivilegeExitKind::InterruptReturn, 5) => (
                AsmPrivilegeExitKind::InterruptReturn,
                read_u64_operands(self, raw_inputs)?,
                None,
                None,
            ),
            (AsmPrivilegeExitKind::InterruptReturn, 6) => {
                let operands = read_u64_operands(self, &raw_inputs[..5])?;
                let (regs_expr, regs_access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    raw_inputs[5],
                    64,
                    15,
                    false,
                    "iretq restored register block",
                    source,
                )?;
                (
                    AsmPrivilegeExitKind::InterruptReturnFullContext,
                    operands,
                    None,
                    Some((regs_expr, regs_access)),
                )
            }
            (AsmPrivilegeExitKind::SystemReturn, 2) => (
                AsmPrivilegeExitKind::SystemReturn,
                read_u64_operands(self, raw_inputs)?,
                None,
                None,
            ),
            (AsmPrivilegeExitKind::SystemReturn, 4) => {
                let operands = read_u64_operands(self, &raw_inputs[..3])?;
                let (regs_expr, regs_access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    raw_inputs[3],
                    64,
                    15,
                    false,
                    "sysretq restored register block",
                    source,
                )?;
                (
                    AsmPrivilegeExitKind::SystemReturnFullContext,
                    operands,
                    None,
                    Some((regs_expr, regs_access)),
                )
            }
            _ => {
                return Err(reject(
                    id,
                    source,
                    "privilege-exit instruction operand count disagrees with its catalog signature",
                ));
            }
        };
        Ok((
            Statement::PrivilegeExit {
                kind,
                operands,
                frame,
                restored_registers,
                source_machine_control,
                machine_control,
                source_interrupt_control,
                interrupt_control,
                source,
            },
            contract.clobbers,
        ))
    }

    pub(in crate::read) fn assembly_call_statement(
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
            if operation == AsmRegisterOperation::ModelSpecificWrite
                && let [index_handle, value_handle] = raw_inputs
                && let Some(statement) = self.assembly_sealed_msr_entry_write(
                    id,
                    slots,
                    *index_handle,
                    *value_handle,
                    source,
                )?
            {
                return Ok(Some(statement));
            }
            let (inputs, source_service, service, contract) =
                self.assembly_register_operation(id, slots, name, operation, raw_inputs, source)?;
            return Ok(Some((
                Statement::RegisterAccess {
                    operation,
                    inputs,
                    entry_target: None,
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
        let fx = match name {
            "asm#fxsave64" => Some(AsmFxStateOperation::Save),
            "asm#fxrstor64" => Some(AsmFxStateOperation::Restore),
            _ => None,
        };
        if let Some(operation) = fx {
            return self
                .assembly_fx_state(id, slots, operation, raw_inputs, source)
                .map(Some);
        }
        let exit = match name {
            "asm#iretq" => Some(AsmPrivilegeExitKind::InterruptReturn),
            "asm#sysretq" => Some(AsmPrivilegeExitKind::SystemReturn),
            _ => None,
        };
        if let Some(kind) = exit {
            return self
                .assembly_privilege_exit(id, slots, kind, raw_inputs, source)
                .map(Some);
        }
        if name == "asm#int" {
            return self
                .assembly_software_interrupt(id, slots, raw_inputs, source)
                .map(Some);
        }
        Ok(None)
    }

    fn assembly_software_interrupt(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        raw_inputs: &[ExpressionHandle],
        source: SourceOrigin,
    ) -> Checked<(Statement, &'static [&'static str])> {
        let [vector_handle] = raw_inputs else {
            return Err(reject(
                id,
                source,
                "software interrupt `int` requires one constant u8 vector operand",
            ));
        };
        let Some(AsmCatalogEntry::Contract(contract)) = asm_catalog_entry("int") else {
            return Err(foreign(
                id,
                "software interrupt without an instruction contract",
            ));
        };
        let u8_scalar = ScalarType::Integer(
            IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is a valid carrier"),
        );
        let vector_expr =
            self.expression(id, slots, *vector_handle, Some(ValueType::plain(u8_scalar)))?;
        let vector = match vector_expr.kind {
            ExpressionKind::Integer(semantic_vocabulary::IntegerValue::Unsigned(v)) => {
                u8::try_from(v).map_err(|_| {
                    reject(
                        id,
                        vector_expr.source,
                        "software interrupt vector must be a u8 constant in 0..=255",
                    )
                })?
            }
            _ => {
                return Err(reject(
                    id,
                    vector_expr.source,
                    "software interrupt `int` requires a constant u8 vector literal",
                ));
            }
        };
        let (source_service, service) = self.resolve_service_vocabulary(
            id,
            CoreVocabulary::MachineControlService,
            "MachineControl",
            source,
        )?;
        let _ = self.resolve_service_vocabulary(
            id,
            CoreVocabulary::InterruptControlService,
            "InterruptControl",
            source,
        )?;
        Ok((
            Statement::RegisterAccess {
                operation: AsmRegisterOperation::SoftwareInterrupt(vector),
                inputs: Vec::new(),
                entry_target: None,
                source_service: Some(source_service),
                service: Some(service),
                source,
            },
            contract.clobbers,
        ))
    }

    pub(in crate::read) fn assembly_call_expression(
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

    fn read_descriptor_array_argument(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        raw: ExpressionHandle,
        element_bits: u16,
        expected_len: u64,
        require_mutable: bool,
        role: &'static str,
        source: SourceOrigin,
    ) -> Checked<(Expression, language_core::ReferenceAccess)> {
        let (operand, access, via_reference) = match self.node(id, raw)? {
            ExpressionNode::Borrow(borrow) => {
                let operand = self.expression(id, slots, borrow.target, None)?;
                if let ExpressionKind::Slot(slot) = &operand.kind
                    && let Some(source_access) = slots[*slot].borrowed
                {
                    let permitted = match source_access {
                        language_core::ReferenceAccess::Mutable => true,
                        language_core::ReferenceAccess::Shared => {
                            borrow.access == language_core::ReferenceAccess::Shared
                        }
                        language_core::ReferenceAccess::WriteOnly => {
                            borrow.access == language_core::ReferenceAccess::WriteOnly
                        }
                    };
                    if !permitted {
                        return Err(reject(
                            id,
                            operand.source,
                            format!("descriptor {role} borrow exceeds its source access"),
                        ));
                    }
                }
                (operand, borrow.access, false)
            }
            _ => {
                let operand = self.expression(id, slots, raw, None)?;
                let borrowed = match &operand.kind {
                    ExpressionKind::Slot(slot) => slots[*slot].borrowed,
                    _ => None,
                };
                if let Some(access) = borrowed {
                    (operand, access, false)
                } else if let Some(ty @ ValueType::Record(..)) = operand.result
                    && let Some((referent, access)) = self.reference_referent(id, ty)?
                {
                    let access = match access {
                        terminal_psi::StructuralAccess::SharedBorrow => {
                            language_core::ReferenceAccess::Shared
                        }
                        terminal_psi::StructuralAccess::MutableBorrow => {
                            language_core::ReferenceAccess::Mutable
                        }
                        terminal_psi::StructuralAccess::WriteOnlyBorrow => {
                            language_core::ReferenceAccess::WriteOnly
                        }
                        _ => {
                            return Err(reject(
                                id,
                                operand.source,
                                format!("descriptor {role} must be a borrowed fixed array"),
                            ));
                        }
                    };
                    (
                        Expression {
                            call_context: None,
                            source: operand.source,
                            result: Some(referent),
                            kind: ExpressionKind::Referent(Box::new(operand)),
                        },
                        access,
                        true,
                    )
                } else {
                    return Err(reject(
                        id,
                        operand.source,
                        format!("descriptor {role} must be a borrowed fixed array"),
                    ));
                }
            }
        };
        let access_ok = if require_mutable {
            access == language_core::ReferenceAccess::Mutable
        } else {
            matches!(
                access,
                language_core::ReferenceAccess::Shared | language_core::ReferenceAccess::Mutable
            )
        };
        if !access_ok {
            return Err(reject(
                id,
                source,
                format!("descriptor {role} borrow does not match its required access"),
            ));
        }
        let Some(ValueType::Record(record, qualification, _)) = operand.result else {
            return Err(reject(
                id,
                operand.source,
                format!(
                    "descriptor {role} must be an unqualified `[u{element_bits}; {expected_len}]` array"
                ),
            ));
        };
        if !qualification.domains.is_empty() || qualification.policy.is_some() {
            return Err(reject(
                id,
                operand.source,
                "descriptor operand cannot carry a domain qualification",
            ));
        }
        let valid_array = match self.data_type(id, record)?.shape {
            crate::StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Literal(len),
            } if len == expected_len
                && qualification.domains.is_empty()
                && qualification.policy.is_none() =>
            {
                matches!(
                    self.data_type(id, element)?.shape,
                    crate::StorageShape::PrimitiveScalar {
                        scalar_type: ScalarType::Integer(integer),
                        qualification: element_qualification,
                    } if element_qualification.domains.is_empty()
                        && element_qualification.policy.is_none()
                        && !integer.is_address()
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.bits() == Some(element_bits)
                )
            }
            _ => false,
        };
        if !valid_array {
            return Err(reject(
                id,
                operand.source,
                format!(
                    "descriptor {role} must be an unqualified `[u{element_bits}; {expected_len}]` array"
                ),
            ));
        }
        let Some(root) = crate::read::storage_path::root_slot(id, &operand, &self.captures)? else {
            return Err(reject(
                id,
                operand.source,
                "descriptor operand has no addressable storage root",
            ));
        };
        if slots[root].erased {
            return Err(reject(
                id,
                operand.source,
                "descriptor operand borrows erased storage",
            ));
        }
        if require_mutable
            && !via_reference
            && slots[root].borrowed != Some(language_core::ReferenceAccess::Mutable)
            && !(slots[root].borrowed.is_none() && slots[root].assignable)
        {
            return Err(reject(
                id,
                operand.source,
                format!("descriptor {role} requires mutable backing"),
            ));
        }
        Ok((operand, access))
    }

    fn descriptor_entries_operand(
        &self,
        id: MachineId,
        call: &TableCallExpression,
        min_entries: u16,
        source: SourceOrigin,
    ) -> Checked<u16> {
        self.typed
            .bodyless_callable_signature(call.authored_machine_application, call.target_symbol)
            .map_err(|reason| foreign(id, reason))?
            .ok_or_else(|| {
                foreign(
                    id,
                    "descriptor control call has no prepared closed declaration contract",
                )
            })?;
        let [binding] = self
            .typed
            .expression_table
            .static_machine_application_bindings(call.authored_machine_application)
        else {
            return Err(foreign(
                id,
                "descriptor control call requires one closed entry-count constant",
            ));
        };
        let crate::source_state::static_applications::StaticMachineBindingValue::Const(reference) =
            binding.value
        else {
            return Err(foreign(
                id,
                "descriptor control entry-count operand must be a closed constant",
            ));
        };
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            return Err(foreign(
                id,
                "descriptor control entry-count operand has an invalid type reference",
            ));
        }
        let literal = self
            .typed
            .static_const_literal_from_type_reference(reference)
            .ok_or_else(|| {
                crate::publication::identity(
                    id,
                    "descriptor control entry-count operand has no integer value",
                )
            })?;
        let value = literal
            .value_bignum()
            .and_then(|value| value.to_u64())
            .and_then(|value| u16::try_from(value).ok());
        match value {
            Some(entries) if (min_entries..=8192).contains(&entries) => Ok(entries),
            _ => Err(reject(
                id,
                source,
                format!("descriptor-table entry count must be within {min_entries}..=8192"),
            )),
        }
    }

    fn validate_descriptor_control_call_shape(
        &self,
        id: MachineId,
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<()> {
        let namespace = self
            .typed
            .expression_table
            .name_path_node(call.receiver)
            .map_or_else(SymbolHandle::invalid, |path| path.symbol);
        if call
            .operational_acknowledgement
            .has_waiting_acknowledgement()
        {
            return Err(reject(
                id,
                source,
                "synchronous descriptor control operation does not suspend or block",
            ));
        }
        if !call.evidence_arguments.is_empty() {
            return Err(reject(
                id,
                source,
                "descriptor control call does not accept evidence arguments",
            ));
        }
        if call.receiver.is_valid() && !self.names_requirement(call.target_symbol, namespace) {
            return Err(reject(
                id,
                source,
                "descriptor control call cannot take a runtime value receiver",
            ));
        }
        if call.build_selection.is_valid()
            || call.static_requirement_dispatch.is_some()
            || call.requirement_application.is_valid()
            || call.exact_coercion_target.is_valid()
            || call.static_machine_parameter.is_valid()
            || call.quotient_operation.is_some()
            || call.private_layout_operation.is_some()
            || call.installed_interrupt_operation.is_some()
            || call.layout_query.is_some()
            || call.native_code_layout.is_some()
        {
            return Err(foreign(
                id,
                "descriptor control call carries conflicting call metadata",
            ));
        }
        Ok(())
    }

    pub(in crate::read) fn descriptor_control_call_expression(
        &mut self,
        id: MachineId,
        slots: &[Slot],
        call: &TableCallExpression,
        source: SourceOrigin,
    ) -> Checked<Option<Expression>> {
        use crate::body::DescriptorControlOperation;
        use language_core::core_vocabulary::{SegmentSelectorOperation, TaskRegisterOperation};
        use language_core::descriptor_tables::{SegmentRegister, SegmentReload};

        if !call.target_symbol.is_valid() {
            return Ok(None);
        }
        let machine_symbol = self
            .typed
            .machine_by_symbol(call.target_symbol)
            .or_else(|| self.typed.machine_holding_state(call.target_symbol))
            .map(|machine| machine.symbol)
            .unwrap_or(call.target_symbol);
        let vocabulary = self.typed.core_vocabulary(machine_symbol);
        if !matches!(
            vocabulary,
            Some(CoreVocabulary::TaskRegister(_) | CoreVocabulary::SegmentSelector(_))
        ) {
            return Ok(None);
        }
        self.visible_to(id, machine_symbol)?;
        self.direct_selection(
            id,
            call.target_symbol,
            call.authored_call_selection,
            call.authored_call_binding,
        )?;
        self.validate_descriptor_control_call_shape(id, call, source)?;
        let (source_service, service) = self.resolve_service_vocabulary(
            id,
            CoreVocabulary::MachineControlService,
            "MachineControl",
            source,
        )?;
        let raw_inputs = self
            .typed
            .expression_table
            .expression_handles(call.arguments)
            .to_vec();
        let u16_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 16).expect("u16 is valid"));
        let u8_scalar =
            ScalarType::Integer(IntegerType::new(IntegerSign::Unsigned, 8).expect("u8 is valid"));
        let read_selector_arg = |this: &mut Self,
                                 handle: ExpressionHandle|
         -> Checked<Expression> {
            let expr = this.expression(id, slots, handle, Some(ValueType::plain(u16_scalar)))?;
            if expr.result.and_then(ValueType::scalar) != Some(u16_scalar) {
                return Err(reject(
                    id,
                    expr.source,
                    "descriptor selector operand must be `u16`",
                ));
            }
            Ok(expr)
        };

        let (operation, result_scalar) = match vocabulary {
            Some(CoreVocabulary::TaskRegister(TaskRegisterOperation::Read)) => {
                if !raw_inputs.is_empty() {
                    return Err(reject(id, source, "read_task_register takes no arguments"));
                }
                (
                    DescriptorControlOperation::ReadTaskRegister {
                        source_service,
                        service,
                    },
                    u16_scalar,
                )
            }
            Some(CoreVocabulary::SegmentSelector(
                selector_op @ (SegmentSelectorOperation::ReadCode
                | SegmentSelectorOperation::ReadData
                | SegmentSelectorOperation::ReadExtra
                | SegmentSelectorOperation::ReadStack
                | SegmentSelectorOperation::ReadFs
                | SegmentSelectorOperation::ReadGs),
            )) => {
                if !raw_inputs.is_empty() {
                    return Err(reject(
                        id,
                        source,
                        "segment selector read takes no arguments",
                    ));
                }
                let register = match selector_op {
                    SegmentSelectorOperation::ReadCode => SegmentRegister::Code,
                    SegmentSelectorOperation::ReadData => SegmentRegister::Data,
                    SegmentSelectorOperation::ReadExtra => SegmentRegister::Extra,
                    SegmentSelectorOperation::ReadStack => SegmentRegister::Stack,
                    SegmentSelectorOperation::ReadFs => SegmentRegister::Fs,
                    SegmentSelectorOperation::ReadGs => SegmentRegister::Gs,
                    _ => unreachable!(),
                };
                (
                    DescriptorControlOperation::ReadSegmentSelector {
                        register,
                        source_service,
                        service,
                    },
                    u16_scalar,
                )
            }
            Some(CoreVocabulary::SegmentSelector(
                reload_op @ (SegmentSelectorOperation::ReloadCode
                | SegmentSelectorOperation::ReloadData),
            )) => {
                let [gdt_handle, selector_handle, scratch_handle] = raw_inputs.as_slice() else {
                    return Err(reject(
                        id,
                        source,
                        "segment reload requires GDT, selector and scratch arguments",
                    ));
                };
                let entries = self.descriptor_entries_operand(id, call, 1, source)?;
                let (gdt, _) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    *gdt_handle,
                    64,
                    u64::from(entries),
                    true,
                    "GDT",
                    source,
                )?;
                let selector = read_selector_arg(self, *selector_handle)?;
                let (scratch, _) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    *scratch_handle,
                    8,
                    10,
                    true,
                    "scratch",
                    source,
                )?;
                let kind = match reload_op {
                    SegmentSelectorOperation::ReloadCode => SegmentReload::Code,
                    SegmentSelectorOperation::ReloadData => SegmentReload::Data,
                    _ => unreachable!(),
                };
                (
                    DescriptorControlOperation::ReloadSegmentDescriptors {
                        kind,
                        entries,
                        gdt: Box::new(gdt),
                        selector: Box::new(selector),
                        scratch: Box::new(scratch),
                        source_service,
                        service,
                    },
                    u8_scalar,
                )
            }
            Some(CoreVocabulary::TaskRegister(TaskRegisterOperation::Activate)) => {
                let [
                    gdt_handle,
                    task_state_handle,
                    selector_handle,
                    scratch_handle,
                ] = raw_inputs.as_slice()
                else {
                    return Err(reject(
                        id,
                        source,
                        "activate_task_register requires GDT, task state, selector and scratch arguments",
                    ));
                };
                let entries = self.descriptor_entries_operand(id, call, 2, source)?;
                let (gdt, _) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    *gdt_handle,
                    64,
                    u64::from(entries),
                    true,
                    "GDT",
                    source,
                )?;
                let (task_state, task_state_access) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    *task_state_handle,
                    8,
                    104,
                    false,
                    "task state",
                    source,
                )?;
                let selector = read_selector_arg(self, *selector_handle)?;
                let (scratch, _) = self.read_descriptor_array_argument(
                    id,
                    slots,
                    *scratch_handle,
                    8,
                    10,
                    true,
                    "scratch",
                    source,
                )?;
                (
                    DescriptorControlOperation::ActivateTaskRegister {
                        entries,
                        gdt: Box::new(gdt),
                        task_state: Box::new(task_state),
                        task_state_access,
                        selector: Box::new(selector),
                        scratch: Box::new(scratch),
                        source_service,
                        service,
                    },
                    u8_scalar,
                )
            }
            _ => unreachable!(),
        };
        Ok(Some(Expression {
            call_context: None,
            kind: ExpressionKind::DescriptorControl(operation),
            result: Some(ValueType::plain(result_scalar)),
            source,
        }))
    }

    pub(crate) fn is_pending_interrupt_acknowledgement_type(&self, value_type: ValueType) -> bool {
        let ValueType::Record(record, qualification, _) = value_type else {
            return false;
        };
        let is_ack_type = self.record_sources.get(record).is_some_and(|src| {
            self.typed.core_vocabulary(src.declaration)
                == Some(CoreVocabulary::InterruptAcknowledgement)
        });
        let is_pending = qualification.domains.members().any(|domain| {
            self.typed.core_vocabulary(domain.declaration)
                == Some(CoreVocabulary::InterruptAcknowledgementPending)
        });
        is_ack_type && is_pending
    }

    pub(crate) fn has_pending_interrupt_acknowledgement_parameter(
        &self,
        id: MachineId,
        structural_type: semantic_vocabulary::StructuralTypeId,
    ) -> bool {
        let Some(signature) = self.signatures.get(id) else {
            return false;
        };
        signature
            .parameters
            .iter()
            .enumerate()
            .any(|(position, value_type)| {
                signature.borrowed(position).is_none()
                    && matches!(value_type, ValueType::Record(record, _, _) if *record == structural_type)
                    && self.is_pending_interrupt_acknowledgement_type(*value_type)
            })
    }

    fn is_u64_fixed_array_record(
        &self,
        id: MachineId,
        record: semantic_vocabulary::StructuralTypeId,
        expected_len: u64,
    ) -> Checked<bool> {
        let valid = match self.data_type(id, record)?.shape {
            crate::StorageShape::FixedArray {
                element,
                qualification,
                length: terminal_psi::ArrayExtent::Literal(len),
            } if len == expected_len
                && qualification.domains.is_empty()
                && qualification.policy.is_none() =>
            {
                matches!(
                    self.data_type(id, element)?.shape,
                    crate::StorageShape::PrimitiveScalar {
                        scalar_type: ScalarType::Integer(integer),
                        qualification: element_qualification,
                    } if element_qualification.domains.is_empty()
                        && element_qualification.policy.is_none()
                        && !integer.is_address()
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.bits() == Some(64)
                )
            }
            _ => false,
        };
        Ok(valid)
    }

    fn classify_hardware_entry(
        &self,
        id: MachineId,
        slots: &[Slot],
        parameter_count: usize,
        is_machine_body: bool,
        blocks: &[AssemblyGraphBlock],
        result: Option<ValueType>,
        source: SourceOrigin,
    ) -> Checked<Option<AssemblyHardwareEntry>> {
        if !is_machine_body {
            return Ok(None);
        }
        let has_privilege_exit = blocks
            .iter()
            .any(|block| matches!(block.exit, AssemblyGraphExit::PrivilegeExit));
        if !has_privilege_exit {
            return Ok(None);
        }
        if blocks
            .iter()
            .any(|block| matches!(block.exit, AssemblyGraphExit::Return))
        {
            return Err(reject(
                id,
                source,
                "exact-control hardware-entry asm machine cannot mix ordinary `ret` with privilege exits",
            ));
        }
        if result.is_some() {
            return Err(reject(
                id,
                source,
                "exact-control hardware-entry asm machine must return unit",
            ));
        }
        // A lexical helper is called with ordinary arguments. Its final
        // transfer still proves the privilege-exit obligations, but the
        // caller did not arrive with an IDT or SYSCALL hardware frame.
        if let Some(&caller) = self.symbols.get(id)
            && self.typed.enclosing_machines(caller).next().is_some()
        {
            return Ok(None);
        }
        let mut has_iret = false;
        let mut has_sysret = false;
        for block in blocks {
            for statement in &block.statements {
                if let Statement::PrivilegeExit { kind, .. } = statement {
                    if kind.is_interrupt_return() {
                        has_iret = true;
                    }
                    if kind.is_system_return() {
                        has_sysret = true;
                    }
                }
            }
        }
        let params = slots.get(..parameter_count).unwrap_or(&[]);
        let mut scalar_params = Vec::new();
        let mut structural_params = Vec::new();
        for slot in params {
            if slot.erased {
                continue;
            }
            if slot.borrowed.is_some() || matches!(slot.value_type, ValueType::Record(..)) {
                structural_params.push(slot);
            } else if let Some(scalar) = slot.value_type.scalar() {
                scalar_params.push(scalar);
            } else {
                return Err(reject(
                    id,
                    source,
                    "exact-control hardware-entry asm machine cannot take rigid generic parameters",
                ));
            }
        }
        let is_u64 = |scalar: ScalarType| {
            matches!(
                scalar,
                ScalarType::Integer(integer)
                    if !integer.is_address()
                        && integer.sign() == IntegerSign::Unsigned
                        && integer.bits() == Some(64)
            )
        };
        let is_ack_slot = |slot: &Slot| {
            slot.borrowed.is_none()
                && self.is_pending_interrupt_acknowledgement_type(slot.value_type)
        };
        let borrowed_frame_words = |slot: &Slot| -> Checked<Option<u64>> {
            if !matches!(
                slot.borrowed,
                Some(
                    language_core::ReferenceAccess::Shared
                        | language_core::ReferenceAccess::Mutable
                )
            ) {
                return Ok(None);
            }
            let ValueType::Record(record, qualification, _) = slot.value_type else {
                return Ok(None);
            };
            if !qualification.domains.is_empty() || qualification.policy.is_some() {
                return Ok(None);
            }
            if self.is_u64_fixed_array_record(id, record, 5)? {
                return Ok(Some(5));
            }
            if self.is_u64_fixed_array_record(id, record, 6)? {
                return Ok(Some(6));
            }
            Ok(None)
        };

        // SYSCALL arrival: `(user_rip: u64, user_rflags: u64, user_rsp: u64)`
        // or zero parameters with `sysretq`.
        if scalar_params.len() == 3 && scalar_params.iter().all(|scalar| is_u64(*scalar)) {
            if structural_params.is_empty()
                || (structural_params.len() == 1 && is_ack_slot(structural_params[0]))
            {
                return Ok(Some(AssemblyHardwareEntry::Syscall));
            }
            return Err(reject(
                id,
                source,
                "SYSCALL exact-control hardware-entry asm machine cannot take unmodeled structural parameters",
            ));
        }
        if !scalar_params.is_empty() {
            return Err(reject(
                id,
                source,
                "exact-control hardware-entry asm machine scalar parameters must be empty (IDT) or `(user_rip: u64, user_rflags: u64, user_rsp: u64)` (SYSCALL)",
            ));
        }
        match structural_params.as_slice() {
            [] => {
                if has_sysret && !has_iret {
                    Ok(Some(AssemblyHardwareEntry::Syscall))
                } else {
                    Ok(Some(AssemblyHardwareEntry::IdtNoErrorCode))
                }
            }
            [only] => {
                if let Some(words) = borrowed_frame_words(only)? {
                    return Ok(Some(if words == 6 {
                        AssemblyHardwareEntry::IdtErrorCode
                    } else {
                        AssemblyHardwareEntry::IdtNoErrorCode
                    }));
                }
                if is_ack_slot(only) {
                    return Ok(Some(if has_sysret && !has_iret {
                        AssemblyHardwareEntry::Syscall
                    } else {
                        AssemblyHardwareEntry::IdtNoErrorCode
                    }));
                }
                Err(reject(
                    id,
                    source,
                    "exact-control hardware-entry asm machine parameter must be a modeled hardware arrival frame (`@[u64; 5]` or `@[u64; 6]`) or `InterruptAcknowledgement in Pending`",
                ))
            }
            [first, second] => {
                if let Some(words) = borrowed_frame_words(first)?
                    && is_ack_slot(second)
                {
                    return Ok(Some(if words == 6 {
                        AssemblyHardwareEntry::IdtErrorCode
                    } else {
                        AssemblyHardwareEntry::IdtNoErrorCode
                    }));
                }
                Err(reject(
                    id,
                    source,
                    "exact-control hardware-entry asm machine parameters must be `(@[u64; 5] | @[u64; 6], InterruptAcknowledgement in Pending)`",
                ))
            }
            _ => Err(reject(
                id,
                source,
                "exact-control hardware-entry asm machine takes more parameters than the x86-64 hardware arrival frame provides",
            )),
        }
    }

    #[allow(clippy::too_many_arguments)]
    pub(in crate::read) fn assembly_machine(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        slots: &[Slot],
        parameter_count: usize,
        graph: &AssemblyControlFlow,
        statements: &[StatementNode],
        result: Option<ValueType>,
    ) -> Checked<(Vec<Statement>, bool)> {
        let typed = self.typed;
        let blocks = typed.statement_table.assembly_blocks(graph.blocks);
        let straight_line_scalar_return = result.is_some()
            && !blocks.is_empty()
            && blocks[..blocks.len() - 1]
                .iter()
                .all(|block| matches!(block.exit, AssemblyExit::Adjacent))
            && matches!(blocks.last().unwrap().exit, AssemblyExit::Return)
            && graph
                .scratch
                .iter()
                .enumerate()
                .filter(|(_, value)| value.is_valid())
                .all(|(position, _)| AsmRegisterView::from_scratch_slot(position).is_some())
            && !statements.iter().any(|row| {
                matches!(
                    row,
                    StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Ensures
                )
            })
            && !slots
                .iter()
                .any(|slot| typed.symbols.name(slot.symbol).starts_with("asm#reg_init#"));
        if !straight_line_scalar_return {
            return self.assembly_graph(
                id,
                owner,
                slots,
                parameter_count,
                graph,
                statements,
                result,
            );
        }
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let mut registers = Vec::new();
        for (position, operand) in graph
            .scratch
            .iter()
            .enumerate()
            .filter(|(_, value)| value.is_valid())
        {
            let view = AsmRegisterView::from_scratch_slot(position).expect(
                "straight-line assembly return verified every scratch slot has a register view",
            );
            let ExpressionNode::Name(path) = self.node(id, *operand)? else {
                return Err(foreign(id, "assembly register has no resolved slot"));
            };
            registers.push((self.slot_of(id, slots, path)?, view));
        }
        let mut initialized = Vec::new();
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
                .ok_or_else(|| foreign(id, "assembly block outside its instruction stream"))?;
            let Some((StatementNode::Assembly(AssemblyControlPoint::Label(label)), local)) =
                local.split_first()
            else {
                return Err(foreign(id, "assembly block has no local entry"));
            };
            if *label != graph.blocks.handle_at(index as u32) {
                return Err(foreign(id, "assembly block names another entry"));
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
                return Err(reject(
                    id,
                    default_site,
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
                if matches!(
                    row,
                    StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Requires
                ) {
                    return Err(reject(
                        id,
                        default_site,
                        "assembly block precondition must appear before instructions",
                    ));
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
                    return Err(foreign(
                        id,
                        "straight-line assembly machine lost its verified exit",
                    ));
                }
            }
        }
        Err(foreign(id, "assembly instruction stream has no exit"))
    }

    #[allow(clippy::too_many_arguments)]
    fn assembly_graph(
        &mut self,
        id: MachineId,
        owner: SymbolHandle,
        slots: &[Slot],
        parameter_count: usize,
        graph: &AssemblyControlFlow,
        statements: &[StatementNode],
        result: Option<ValueType>,
    ) -> Checked<(Vec<Statement>, bool)> {
        let typed = self.typed;
        let unsupported = |what| refuse_at(id, Unserved::Statement(what));
        let mut scratch_slots = Vec::new();
        let mut hardware_registers = Vec::new();
        let mut zf_slot = None;
        for (position, operand) in graph
            .scratch
            .iter()
            .enumerate()
            .filter(|(_, value)| value.is_valid())
        {
            let ExpressionNode::Name(path) = self.node(id, *operand)? else {
                return Err(foreign(id, "assembly register has no resolved slot"));
            };
            let slot = self.slot_of(id, slots, path)?;
            scratch_slots.push(slot);
            if position == ASM_ZERO_FLAG_SLOT {
                zf_slot = Some(slot);
            }
            if let Some(view) = AsmRegisterView::from_scratch_slot(position) {
                hardware_registers.push((slot, view));
            }
        }
        let mut scalar_clause_slots = Vec::new();
        let mut structural_clause_slots = Vec::new();
        let mut clause_values = vec![None; slots.len()];
        for (index, slot) in slots.iter().enumerate() {
            if slot.borrowed.is_some() || matches!(slot.value_type, ValueType::Record(_, _, _)) {
                structural_clause_slots.push(index);
            } else if slot.value_type.scalar().is_some() {
                scalar_clause_slots.push(index);
                clause_values[index] = Some(
                    ValueId::new(scalar_clause_slots.len() as u64)
                        .ok_or_else(|| foreign(id, "assembly clause slot identity overflow"))?,
                );
            }
        }
        let scope = ClauseScope {
            slots,
            values: &clause_values,
            bound: &[],
            owner,
            result: ResultTerm::Absent("an assembly block contract cannot name the machine result"),
            subject: None,
            formal_fields: true,
            logical: None,
        };
        let default_site = self
            .typed
            .symbols
            .symbol_provenance_source_span(owner)
            .map(SourceOrigin::of)
            .unwrap_or(SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent));
        let blocks = typed.statement_table.assembly_blocks(graph.blocks);
        if blocks.is_empty() {
            return Err(foreign(id, "assembly instruction stream has no blocks"));
        }
        let mut lowered_blocks = Vec::with_capacity(blocks.len());
        for (index, block) in blocks.iter().enumerate() {
            let start = block.start as usize;
            let local = statements
                .get(start..)
                .and_then(|tail| tail.get(..block.count as usize))
                .ok_or_else(|| foreign(id, "assembly block outside its instruction stream"))?;
            let Some((StatementNode::Assembly(AssemblyControlPoint::Label(label)), local)) =
                local.split_first()
            else {
                return Err(foreign(id, "assembly block has no local entry"));
            };
            if *label != graph.blocks.handle_at(index as u32) {
                return Err(foreign(id, "assembly block names another entry"));
            }
            let requires_count = local
                .iter()
                .take_while(|row| {
                    matches!(
                        row,
                        StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Requires
                    )
                })
                .count();
            let mut block_source = default_site;
            let mut requires = Vec::with_capacity(requires_count);
            for row in &local[..requires_count] {
                let StatementNode::AssemblyFact(fact) = row else {
                    unreachable!()
                };
                let fact = typed.proof_facts.get(fact.fact);
                if let crate::source_state::domain::ProofFact::Proposition(application) = fact {
                    let (clause, text) = self.named_proposition(id, &scope, application)?;
                    if let Some(span) = text.source {
                        block_source = SourceOrigin::of(span);
                    }
                    requires.push(clause);
                } else {
                    let expression = self.fact(id, fact)?;
                    block_source = SourceOrigin::of(typed.expression_table.source_span(expression));
                    requires.push(self.clause(id, &scope, expression)?);
                }
            }
            // assembly.md, "Contracts and clobbers": a cyclic `asm machine`
            // block ranks its loop by one of its registers.
            let ranks_count = local[requires_count..]
                .iter()
                .take_while(|row| {
                    matches!(
                        row,
                        StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Ranks
                    )
                })
                .count();
            let mut ranking = None;
            for row in &local[requires_count..requires_count + ranks_count] {
                let StatementNode::AssemblyFact(fact) = row else {
                    unreachable!()
                };
                let fact = typed.proof_facts.get(fact.fact);
                if matches!(fact, crate::source_state::domain::ProofFact::Proposition(_)) {
                    return Err(reject(
                        id,
                        default_site,
                        "an assembly loop ranks by one register of its block, such as `terminates by eax -> |nat|::Nat::Descending`",
                    ));
                }
                let expression = self.fact(id, fact)?;
                let site = SourceOrigin::of(typed.expression_table.source_span(expression));
                let ExpressionNode::Name(path) = self.node(id, expression)? else {
                    return Err(reject(
                        id,
                        site,
                        "an assembly loop ranks by one register of its block, such as `terminates by eax -> |nat|::Nat::Descending`",
                    ));
                };
                let slot = self.slot_of(id, slots, path)?;
                if !hardware_registers
                    .iter()
                    .any(|(register, _)| *register == slot)
                {
                    return Err(reject(
                        id,
                        site,
                        "an assembly loop ranks by one register of its block, such as `terminates by eax -> |nat|::Nat::Descending`",
                    ));
                }
                if !matches!(
                    slots[slot].value_type.scalar(),
                    Some(semantic_vocabulary::ScalarType::Integer(_))
                ) {
                    return Err(reject(
                        id,
                        site,
                        "an assembly loop rank register must hold an integer",
                    ));
                }
                ranking = Some(slot);
            }
            let tail = &local[requires_count + ranks_count..];
            let body_end = tail
                .iter()
                .position(|row| matches!(row, StatementNode::AssemblyFact(_)))
                .unwrap_or(tail.len());
            let mut body = Vec::new();
            for row in &tail[..body_end] {
                match row {
                    StatementNode::Call(call) => {
                        if let Some((statement, clobbers)) =
                            self.assembly_call_statement(id, slots, call)?
                        {
                            body.push(statement);
                            for &(reg_slot, view) in &hardware_registers {
                                let (_, _, parent) =
                                    scratch_register(view.name()).expect("modeled register view");
                                if clobbers.contains(&parent) {
                                    body.push(Statement::AssemblyRegister { slot: reg_slot });
                                }
                            }
                        } else {
                            return Err(unsupported(
                                "assembly block contains a call outside the instruction catalog",
                            ));
                        }
                    }
                    StatementNode::Assignment(assignment) => {
                        let clobbers = if let ExpressionNode::Call(call) =
                            self.node(id, assignment.value)?
                            && let Some(name) =
                                self.asm_intrinsic_name(call.target_symbol, call.target.as_str())
                            && let Some(mnemonic) = asm_intrinsic_mnemonic(name)
                            && let Some(AsmCatalogEntry::Contract(contract)) =
                                asm_catalog_entry(mnemonic)
                        {
                            Some(contract.clobbers)
                        } else {
                            None
                        };
                        let statement = self.assignment(id, slots, assignment)?;
                        let bound_slot = match &statement {
                            Statement::Bind { slot, .. } => Some(*slot),
                            _ => None,
                        };
                        body.push(statement);
                        if let Some(clobbers) = clobbers {
                            for &(reg_slot, view) in &hardware_registers {
                                if bound_slot == Some(reg_slot) {
                                    continue;
                                }
                                let (_, _, parent) =
                                    scratch_register(view.name()).expect("modeled register view");
                                if clobbers.contains(&parent) {
                                    body.push(Statement::AssemblyRegister { slot: reg_slot });
                                }
                            }
                        }
                    }
                    StatementNode::Evaluate {
                        expression,
                        discards_result,
                    } => {
                        body.push(self.evaluated_expression(
                            id,
                            slots,
                            *expression,
                            *discards_result,
                        )?);
                    }
                    _ => {
                        return Err(unsupported(
                            "assembly instruction or block guarantee without checked semantics",
                        ));
                    }
                }
            }
            let ensures_tail = &tail[body_end..];
            let ensures_count = ensures_tail
                .iter()
                .take_while(|row| {
                    matches!(
                        row,
                        StatementNode::AssemblyFact(fact) if fact.kind == AssemblyFactKind::Ensures
                    )
                })
                .count();
            if ensures_count != ensures_tail.len() {
                return Err(reject(
                    id,
                    block_source,
                    "assembly instruction after block exit guarantee",
                ));
            }
            let mut ensures = Vec::with_capacity(ensures_count);
            for row in &ensures_tail[..ensures_count] {
                let StatementNode::AssemblyFact(fact) = row else {
                    unreachable!()
                };
                let fact = typed.proof_facts.get(fact.fact);
                if let crate::source_state::domain::ProofFact::Proposition(application) = fact {
                    let (clause, text) = self.named_proposition(id, &scope, application)?;
                    if matches!(block_source, SourceOrigin::Unpositioned(_))
                        && let Some(span) = text.source
                    {
                        block_source = SourceOrigin::of(span);
                    }
                    ensures.push(clause);
                } else {
                    let expression = self.fact(id, fact)?;
                    if matches!(block_source, SourceOrigin::Unpositioned(_)) {
                        block_source =
                            SourceOrigin::of(typed.expression_table.source_span(expression));
                    }
                    ensures.push(self.clause(id, &scope, expression)?);
                }
            }
            let exit = match block.exit {
                AssemblyExit::Fallthrough | AssemblyExit::Adjacent => {
                    AssemblyGraphExit::Fallthrough
                }
                AssemblyExit::Jump(target) => {
                    let target_index =
                        graph
                            .blocks
                            .handles()
                            .position(|handle| handle == target)
                            .ok_or_else(|| foreign(id, "assembly jump target outside its graph"))?;
                    AssemblyGraphExit::Jump(target_index)
                }
                AssemblyExit::ZeroFlag(target, when_set) => {
                    let target_index = graph
                        .blocks
                        .handles()
                        .position(|handle| handle == target)
                        .ok_or_else(|| {
                        foreign(id, "assembly branch target outside its graph")
                    })?;
                    let zf_slot = zf_slot.ok_or_else(|| {
                        foreign(id, "assembly zero-flag branch has no zero-flag slot")
                    })?;
                    AssemblyGraphExit::ZeroFlag {
                        zf_slot,
                        target: target_index,
                        when_set,
                    }
                }
                AssemblyExit::EnclosingTransition => {
                    return Err(unsupported(
                        "assembly transition to an enclosing Omega state",
                    ));
                }
                AssemblyExit::Return => AssemblyGraphExit::Return,
                AssemblyExit::PrivilegeExit => AssemblyGraphExit::PrivilegeExit,
            };
            lowered_blocks.push(AssemblyGraphBlock {
                label: block.label.as_str().to_owned(),
                requires,
                ranking,
                statements: body,
                ensures,
                exit,
                source: block_source,
            });
        }
        let hardware_entry = self.classify_hardware_entry(
            id,
            slots,
            parameter_count,
            graph.is_machine_body,
            &lowered_blocks,
            result,
            default_site,
        )?;
        let returns = lowered_blocks
            .iter()
            .any(|block| matches!(block.exit, AssemblyGraphExit::Return));
        Ok((
            vec![Statement::AssemblyGraph {
                hardware_entry,
                scratch_slots,
                hardware_registers,
                scalar_clause_slots,
                structural_clause_slots,
                result_type: result,
                blocks: lowered_blocks,
                source: default_site,
            }],
            returns,
        ))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use crate::source_state::name::Identifier;
    use crate::source_state::statement::{AssemblyBlock, StatementNode, TableAssemblyFact};
    use crate::source_symbols::SymbolTableBuilder;
    use symbols::{SymbolKind, SymbolNameRef};
    use terminal_check_tables::RefusalReason::{ForeignIdentity, Unsupported, Violation};

    fn empty_typed() -> (TypedTrees, SymbolHandle) {
        let mut builder = SymbolTableBuilder::default();
        let root = builder.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let machine_sym = builder
            .insert_children(
                root,
                [(SymbolKind::Machine, SymbolNameRef::Static("entry"))],
            )
            .handles()
            .next()
            .unwrap();
        let typed = TypedTrees {
            symbols: builder.finish(),
            ..Default::default()
        };
        (typed, machine_sym)
    }

    fn single_block_graph(
        typed: &mut TypedTrees,
        count: u32,
        exit: AssemblyExit,
    ) -> (AssemblyControlFlow, arena::Handle<AssemblyBlock>) {
        let blocks = typed
            .statement_table
            .insert_assembly_blocks([AssemblyBlock {
                label: Identifier::generated("entry"),
                start: 0,
                count,
                exit,
            }]);
        let label = blocks.handle_at(0);
        (
            AssemblyControlFlow {
                blocks,
                ..Default::default()
            },
            label,
        )
    }

    #[test]
    fn assembly_graph_classifies_handoff_violations_and_unsupported_exits() {
        let machine = MachineId::new(1).unwrap();
        let (mut typed, owner) = empty_typed();

        let (valid_graph, return_label) = single_block_graph(&mut typed, 1, AssemblyExit::Return);
        let valid_statements = [StatementNode::Assembly(AssemblyControlPoint::Label(
            return_label,
        ))];

        // Positive twin: a well-formed single-block return lowers cleanly.
        {
            let mut program = Program::new(&typed, false);
            let (lowered, returns) = program
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &valid_graph,
                    &valid_statements,
                    None,
                )
                .unwrap();
            assert!(returns);
            assert_eq!(lowered.len(), 1);
        }

        // Broken Stage 03 handoffs report ForeignIdentity rather than Unsupported.
        let empty_graph = AssemblyControlFlow::default();
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(machine, owner, &[], 0, &empty_graph, &[], None)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(machine, owner, &[], 0, &valid_graph, &[], None)
                .unwrap_err()
                .reason,
            ForeignIdentity
        );
        let wrong_label_statements = [StatementNode::Assembly(AssemblyControlPoint::Label(
            arena::Handle::invalid(),
        ))];
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &valid_graph,
                    &wrong_label_statements,
                    None
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        let (bad_jump_graph, bad_jump_label) =
            single_block_graph(&mut typed, 1, AssemblyExit::Jump(arena::Handle::invalid()));
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &bad_jump_graph,
                    &[StatementNode::Assembly(AssemblyControlPoint::Label(
                        bad_jump_label
                    ))],
                    None,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // ZeroFlag branch targeting its own valid block, but without a zero-flag scratch slot.
        let (self_zf_graph, self_zf_label) =
            single_block_graph(&mut typed, 1, AssemblyExit::Return);
        typed.statement_table.assembly_block_mut(self_zf_label).exit =
            AssemblyExit::ZeroFlag(self_zf_label, true);
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &self_zf_graph,
                    &[StatementNode::Assembly(AssemblyControlPoint::Label(
                        self_zf_label
                    ))],
                    None,
                )
                .unwrap_err()
                .reason,
            ForeignIdentity
        );

        // User-facing violation: instruction appearing after a block exit ensures guarantee.
        let (ensures_graph, ensures_label) =
            single_block_graph(&mut typed, 3, AssemblyExit::Return);
        let ensures_statements = [
            StatementNode::Assembly(AssemblyControlPoint::Label(ensures_label)),
            StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Ensures,
                fact: arena::Handle::invalid(),
            }),
            StatementNode::AssemblyFact(TableAssemblyFact {
                kind: AssemblyFactKind::Requires,
                fact: arena::Handle::invalid(),
            }),
        ];
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &ensures_graph,
                    &ensures_statements,
                    None
                )
                .unwrap_err()
                .reason,
            Violation
        );

        // Genuine unimplemented capability: transition from assembly to an enclosing Omega state.
        let (enclosing_graph, enclosing_label) =
            single_block_graph(&mut typed, 1, AssemblyExit::EnclosingTransition);
        assert_eq!(
            Program::new(&typed, false)
                .assembly_graph(
                    machine,
                    owner,
                    &[],
                    0,
                    &enclosing_graph,
                    &[StatementNode::Assembly(AssemblyControlPoint::Label(
                        enclosing_label
                    ))],
                    None,
                )
                .unwrap_err()
                .reason,
            Unsupported
        );
    }

    #[test]
    fn unadmitted_register_write_and_descriptor_control_refusals_classify_accurately() {
        use language_core::inline_assembly::{AsmControlRegister, AsmSystemRegister};

        let machine = MachineId::new(1).unwrap();
        let source = SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent);
        let (mut typed, owner) = empty_typed();

        let unadmitted =
            AsmRegisterOperation::SystemWrite(AsmSystemRegister::Control(AsmControlRegister::Cr2));
        assert!(!unadmitted.is_admitted());
        let refused = Program::new(&typed, false)
            .assembly_register_operation(machine, &[], "asm#write_cr2", unadmitted, &[], source)
            .expect_err("unadmitted catalog write must refuse as ForeignIdentity");
        assert_eq!(refused.reason, ForeignIdentity);

        let recv = typed.expression_table.insert(ExpressionNode::Boolean(true));
        let program = Program::new(&typed, false);

        // Positive: plain direct call with no extra receiver, evidence, or conflicting metadata.
        let clean = TableCallExpression {
            target_symbol: owner,
            ..Default::default()
        };
        program
            .validate_descriptor_control_call_shape(machine, &clean, source)
            .expect("clean descriptor control call shape must pass");

        let with_evidence = TableCallExpression {
            target_symbol: owner,
            evidence_arguments: vec![Identifier::generated("E")].into_boxed_slice(),
            ..Default::default()
        };
        let evidence_err = program
            .validate_descriptor_control_call_shape(machine, &with_evidence, source)
            .expect_err("evidence arguments on descriptor control must reject as Violation");
        assert_eq!(evidence_err.reason, Violation);

        let with_receiver = TableCallExpression {
            target_symbol: owner,
            receiver: recv,
            ..Default::default()
        };
        let receiver_err = program
            .validate_descriptor_control_call_shape(machine, &with_receiver, source)
            .expect_err("runtime receiver on descriptor control must reject as Violation");
        assert_eq!(receiver_err.reason, Violation);

        let conflicting = TableCallExpression {
            target_symbol: owner,
            static_machine_parameter: owner,
            ..Default::default()
        };
        let conflict_err = program
            .validate_descriptor_control_call_shape(machine, &conflicting, source)
            .expect_err("conflicting call metadata must refuse as ForeignIdentity");
        assert_eq!(conflict_err.reason, ForeignIdentity);
    }
}

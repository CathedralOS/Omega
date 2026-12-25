// Lowers Alpha terminators, scalar/structural returns, block structural edge
// bindings, cycle-safe parallel copies, and direct/indirect calls.

use super::*;

impl Selector<'_> {
    pub(super) fn terminator(&mut self, terminator: &Terminator) -> Result<(), String> {
        match terminator {
            Terminator::Jump { successor, .. } => self.successor(successor)?,
            Terminator::Conditional {
                condition,
                when_true,
                when_false,
                ..
            } => {
                let otherwise = self.label();
                self.code
                    .push(Instruction::JumpZero(Value(*condition), otherwise));
                self.successor(when_true)?;
                self.code.push(Instruction::Label(otherwise));
                self.successor(when_false)?;
            }
            Terminator::StructuralCase {
                source,
                indices,
                byte_offset,
                layout,
                pointer_slots,
                cases,
                ..
            } => {
                self.structural_case_terminator(
                    source.place(),
                    pointer_slots,
                    indices,
                    *byte_offset,
                    layout,
                    cases,
                )?;
            }
            Terminator::Return(returned) => {
                self.emit_return(&returned.value)?;
            }
            Terminator::ReturnCleanup { returned, calls } => {
                self.return_cleanup(&returned.value, calls)?;
            }
            Terminator::InvokeNoNormal { call, .. } => {
                self.invoke_no_normal(call)?;
            }
            Terminator::ExternalCompletion {
                kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                ..
            } if terminator.checked_completion_call().is_some() => {
                let call = terminator
                    .checked_completion_call()
                    .expect("checked completion call verified");
                self.invoke_no_normal(&call)?;
            }
            Terminator::ExternalCompletion {
                boundary,
                kind: semantic_vocabulary::ExternalCompletionKind::ProcessExit,
                arguments,
                binding: target_vocabulary::ExternalCompletionBinding::Boundary(binding),
                structural_arguments,
                ..
            } if binding.boundary == *boundary
                && binding.execution
                    == target_vocabulary::BoundaryExecutionBinding::CompilerBuiltin(
                        target_vocabulary::CompilerBuiltinExecution::HostedExitProcessI32,
                    ) =>
            {
                let [argument] = arguments.as_slice() else {
                    return Err("Alpha ProcessExit expects exactly one i32 argument".into());
                };
                if !structural_arguments.is_empty() {
                    return Err("Alpha ProcessExit cannot carry structural arguments".into());
                }
                let source = argument.source.source_value();
                let source_type = self
                    .value_types
                    .binary_search_by_key(&source, |&(id, _)| id)
                    .ok()
                    .map(|position| self.value_types[position].1);
                if !matches!(
                    source_type,
                    Some(ClosedScalarType::Integer(integer))
                        if integer.bits() == 32 && integer.sign() == IntegerSign::Signed
                ) {
                    return Err(format!(
                        "Alpha ProcessExit expects an i32 exit code, found {source_type:?}"
                    ));
                }
                self.code.push(Instruction::Halt(Value(source)));
            }
            Terminator::Crash {
                cause: CrashCause::Trap | CrashCause::Abort,
                ..
            }
            | Terminator::EliminateEmpty { .. } => self.code.push(Instruction::Trap),
            Terminator::ExternalCompletion { .. } | Terminator::PrivilegeExit { .. } => {
                return Err(format!(
                    "unsupported Alpha terminator in {:?}: {terminator:?}",
                    self.machine
                ));
            }
        }
        Ok(())
    }

    pub(super) fn return_cleanup(
        &mut self,
        value: &Returned,
        calls: &[(target_vocabulary::CallSiteOwner, LegalizedScalarCall)],
    ) -> Result<(), String> {
        for (_, cleanup) in calls {
            self.call(cleanup, None, None)?;
        }
        self.emit_return(value)
    }

    pub(super) fn invoke_no_normal(&mut self, call: &LegalizedScalarCall) -> Result<(), String> {
        self.call(call, None, None)?;
        self.code.push(Instruction::Trap);
        Ok(())
    }

    pub(super) fn emit_return(&mut self, value: &Returned) -> Result<(), String> {
        match value {
            Returned::Value { value, .. } => {
                if self.is_wide_value(*value) {
                    let sret_word = self
                        .sret_slot
                        .ok_or("missing Alpha sret slot for wide integer return")?;
                    let slot = self.wide_value_slot(*value)?;
                    self.code.extend([
                        Instruction::LocalAddress(slot),
                        Instruction::Load(TEMP2, SCRATCH),
                        Instruction::Add(SCRATCH, STRIDE),
                        Instruction::Load(TEMP3, SCRATCH),
                        Instruction::LocalAddress(sret_word),
                        Instruction::Load(TEMP1, SCRATCH),
                        Instruction::Store(TEMP1, TEMP2),
                        Instruction::Add(TEMP1, STRIDE),
                        Instruction::Store(TEMP1, TEMP3),
                        Instruction::Imm(RESULT, 0),
                        Instruction::LeaveFrame,
                        Instruction::Return,
                    ]);
                } else {
                    self.code.extend([
                        Instruction::Mov(RESULT, Value(*value)),
                        Instruction::LeaveFrame,
                        Instruction::Return,
                    ]);
                }
            }
            Returned::Unit => {
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
            Returned::Structural { source } => {
                self.emit_structural_return(source.place())?;
            }
            Returned::StructuralParameter { place } | Returned::SharedDescriptor { place } => {
                self.emit_structural_return(*place)?;
            }
        }
        Ok(())
    }

    pub(super) fn emit_structural_return(&mut self, place: PlaceId) -> Result<(), String> {
        match self.result_passing {
            AlphaResultPassing::NoneOrZeroSized => {
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
            AlphaResultPassing::DirectWord { byte_size } => {
                self.local_address(place)?;
                self.load_packed_bytes_to(RESULT, byte_size)?;
                self.code
                    .extend([Instruction::LeaveFrame, Instruction::Return]);
            }
            AlphaResultPassing::IndirectSret { byte_size } => {
                let sret_word = self
                    .sret_slot
                    .ok_or("missing Alpha sret slot for indirect structural return")?;
                self.local_address(place)?;
                self.code.extend([
                    Instruction::Mov(TEMP2, SCRATCH),
                    Instruction::LocalAddress(sret_word),
                    Instruction::Load(TEMP1, SCRATCH),
                ]);
                self.emit_copy_ptr_bytes(byte_size);
                self.code.extend([
                    Instruction::Imm(RESULT, 0),
                    Instruction::LeaveFrame,
                    Instruction::Return,
                ]);
            }
        }
        Ok(())
    }

    pub(super) fn emit_structural_bindings(
        &mut self,
        bindings: &[LegalizedStructuralBinding],
        staging_offset: u8,
    ) -> Result<(), String> {
        if bindings.is_empty() {
            return Ok(());
        }
        let mut borrowed_writes: Vec<(PlaceId, Register)> = Vec::new();
        let mut borrowed_scalar_writes: Vec<(PlaceId, Register, Register)> = Vec::new();
        let mut owned_bindings: Vec<(&LegalizedStructuralBinding, u32)> = Vec::new();
        let mut next_staging = usize::from(FIRST_STAGING) + usize::from(staging_offset);
        for binding in bindings {
            let parameter = binding.semantic.parameter;
            let argument = &binding.semantic.argument;
            let kind = self
                .block_structural_params
                .binary_search_by_key(&parameter, |&(place, _)| place)
                .map(|position| self.block_structural_params[position].1)
                .map_err(|_| format!("unknown Alpha structural block parameter {parameter:?}"))?;
            match kind {
                BlockParamKind::Borrowed {
                    access,
                    structural_type,
                } => {
                    if matches!(
                        access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) && (argument.access == StructuralAccess::SharedBorrow
                        || self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_ok())
                    {
                        return Err(
                            "Alpha cannot bind a shared borrow to a mutable block parameter".into(),
                        );
                    }
                    if next_staging >= 256 {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging = Fixed(next_staging as u8);
                    next_staging += 1;
                    if !argument.path.is_empty() || !binding.indices.is_empty() {
                        self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                    } else {
                        self.local_address(argument.place)?;
                        let deref_reference =
                            self.place_type(argument.place)
                                .ok()
                                .is_some_and(|root_type| {
                                    root_type != structural_type
                                        && self.resolver.as_ref().is_some_and(|resolver| {
                                            resolver.declaration(root_type).ok().is_some_and(
                                                |decl| {
                                                    matches!(
                                                        decl.shape,
                                                        StructuralTypeShape::Reference { .. }
                                                    )
                                                },
                                            )
                                        })
                                });
                        if deref_reference {
                            self.code.push(Instruction::Load(SCRATCH, SCRATCH));
                        }
                    }
                    self.code.push(Instruction::Mov(staging, SCRATCH));
                    borrowed_writes.push((parameter, staging));
                }
                BlockParamKind::BorrowedScalar { access } => {
                    if matches!(
                        access,
                        StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                    ) && (argument.access == StructuralAccess::SharedBorrow
                        || self
                            .readonly_param_places
                            .binary_search(&argument.place)
                            .is_ok())
                    {
                        return Err(
                            "Alpha cannot bind a shared borrow to a mutable scalar block parameter"
                                .into(),
                        );
                    }
                    if next_staging + 2 > 256 {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging_addr = Fixed(next_staging as u8);
                    let staging_codec = Fixed((next_staging + 1) as u8);
                    next_staging += 2;
                    if argument.path.is_empty()
                        && binding.indices.is_empty()
                        && self.is_scalar_ref_descriptor(argument.place)
                    {
                        self.local_address(argument.place)?;
                        self.code.extend([
                            Instruction::Load(staging_addr, SCRATCH),
                            Instruction::Add(SCRATCH, STRIDE),
                            Instruction::Load(staging_codec, SCRATCH),
                        ]);
                    } else if self.try_resolve_scalar_ref_descriptor_prefix(
                        argument.place,
                        &argument.path,
                        &binding.indices,
                    )? {
                        self.code.extend([
                            Instruction::Load(staging_addr, SCRATCH),
                            Instruction::Add(SCRATCH, STRIDE),
                            Instruction::Load(staging_codec, SCRATCH),
                        ]);
                    } else {
                        let closed = if !argument.path.is_empty() || !binding.indices.is_empty() {
                            let projected = self.resolve_local_path(
                                argument.place,
                                &argument.path,
                                &binding.indices,
                            )?;
                            projected
                                .leaf_scalar
                                .ok_or("Alpha borrowed scalar block argument is not a scalar")?
                        } else {
                            self.local_address(argument.place)?;
                            self.scalar_type_for_place(argument.place)?
                        };
                        let codec = scalar_codec_for_closed(closed)?;
                        self.code.extend([
                            Instruction::Mov(staging_addr, SCRATCH),
                            Instruction::Imm(staging_codec, codec),
                        ]);
                    }
                    borrowed_scalar_writes.push((parameter, staging_addr, staging_codec));
                }
                BlockParamKind::Owned { byte_size } => {
                    owned_bindings.push((binding, byte_size));
                }
            }
        }
        if owned_bindings.len() == 1 {
            let (binding, byte_size) = owned_bindings[0];
            let parameter = binding.semantic.parameter;
            let argument = &binding.semantic.argument;
            if byte_size > 0
                && !(parameter == argument.place
                    && argument.path.is_empty()
                    && binding.indices.is_empty())
            {
                if !argument.path.is_empty() || !binding.indices.is_empty() {
                    self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                } else {
                    self.local_address(argument.place)?;
                }
                self.code.push(Instruction::Mov(TEMP2, SCRATCH));
                self.local_address(parameter)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(byte_size);
            }
        } else if owned_bindings.len() >= 2 {
            // Multiple owned structural bindings on one edge may form a swap
            // cycle, so stage every source into `owned_binding_scratch_base`
            // before writing any destination slot.
            let mut staged: Vec<(PlaceId, usize, u32)> = Vec::with_capacity(owned_bindings.len());
            let mut scratch_cursor = 0usize;
            for (binding, byte_size) in owned_bindings {
                if byte_size == 0 {
                    continue;
                }
                let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                if scratch_cursor + words > self.owned_binding_scratch_words {
                    return Err("Alpha owned structural binding scratch exhausted".into());
                }
                let scratch_slot = self.owned_binding_scratch_base + scratch_cursor;
                scratch_cursor += words;
                let argument = &binding.semantic.argument;
                if !argument.path.is_empty() || !binding.indices.is_empty() {
                    self.resolve_local_path(argument.place, &argument.path, &binding.indices)?;
                } else {
                    self.local_address(argument.place)?;
                }
                self.code.extend([
                    Instruction::Mov(TEMP2, SCRATCH),
                    Instruction::LocalAddress(scratch_slot),
                    Instruction::Mov(TEMP1, SCRATCH),
                ]);
                self.emit_copy_ptr_bytes(byte_size);
                staged.push((binding.semantic.parameter, scratch_slot, byte_size));
            }
            for (parameter, scratch_slot, byte_size) in staged {
                self.code.extend([
                    Instruction::LocalAddress(scratch_slot),
                    Instruction::Mov(TEMP2, SCRATCH),
                ]);
                self.local_address(parameter)?;
                self.code.push(Instruction::Mov(TEMP1, SCRATCH));
                self.emit_copy_ptr_bytes(byte_size);
            }
        }
        for (parameter, staging) in borrowed_writes {
            self.raw_local_slot_address(parameter)?;
            self.code.push(Instruction::Store(SCRATCH, staging));
        }
        for (parameter, staging_addr, staging_codec) in borrowed_scalar_writes {
            self.local_address(parameter)?;
            self.code.extend([
                Instruction::Store(SCRATCH, staging_addr),
                Instruction::Add(SCRATCH, STRIDE),
                Instruction::Store(SCRATCH, staging_codec),
            ]);
        }
        Ok(())
    }

    pub(super) fn successor(&mut self, successor: &LegalizedScalarSuccessor) -> Result<(), String> {
        for (_, cleanup) in &successor.cleanup_calls {
            self.call(cleanup, None, None)?;
        }
        if !successor.structural_bindings.is_empty() {
            self.emit_structural_bindings(&successor.structural_bindings, 0)?;
        }
        let mut narrow_copies = Vec::new();
        let mut wide_copies = Vec::new();
        for binding in &successor.bindings {
            if self.is_wide_value(binding.parameter) {
                wide_copies.push((binding.parameter, binding.argument));
            } else {
                narrow_copies.push((Value(binding.parameter), Value(binding.argument)));
            }
        }
        if !wide_copies.is_empty() {
            self.emit_wide_parallel_copy(&wide_copies)?;
        }
        self.parallel_copy(narrow_copies.into_iter().map(Ok))?;
        self.code.push(Instruction::Jump(Label::Block(
            self.machine,
            successor.target,
        )));
        Ok(())
    }

    // Read all sources before writing any destinations, including for cycles.
    pub(super) fn parallel_copy(
        &mut self,
        copies: impl ExactSizeIterator<Item = Result<(Register, Register), String>>,
    ) -> Result<(), String> {
        if copies.len() > 256 - usize::from(FIRST_STAGING) {
            return Err("Alpha staging register bank exhausted".into());
        }
        let mut writes = Vec::with_capacity(copies.len());
        for (index, copy) in copies.enumerate() {
            let (destination, source) = copy?;
            let scratch = Fixed(FIRST_STAGING + index as u8);
            self.code.push(Instruction::Mov(scratch, source));
            writes.push(Instruction::Mov(destination, scratch));
        }
        self.code.extend(writes);
        Ok(())
    }

    pub(super) fn call(
        &mut self,
        call: &LegalizedScalarCall,
        result: Option<ValueId>,
        next: Option<&Terminator>,
    ) -> Result<(), String> {
        let (direct_callee, indirect_callee) = match call.target {
            NativeCallTarget::Machine(callee) => (Some(callee), None),
            NativeCallTarget::Callable { callee, .. } => {
                self.uses_indirect_dispatch = true;
                (None, Some(callee))
            }
        };
        // `claim_transfers` carries static linear-claim ownership transfer metadata
        // already verified by the lowered-form checker and has zero runtime bits;
        // physical argument bytes are governed entirely by `call.arguments`.
        if call.suspension_crossing.is_some()
            || (result.is_some() && call.structural_result.is_some())
            || call
                .crash_continuations
                .iter()
                .any(|route| !matches!(route.cause, CrashCause::Trap | CrashCause::Abort))
            || call.stored_plan_placements(CallingPolicy::Alpha).is_none()
        {
            return Err(format!(
                "unsupported Alpha call contract in {:?}: suspension={} both_results={} crash_causes={:?} has_alpha_plan={}",
                self.machine,
                call.suspension_crossing.is_some(),
                result.is_some() && call.structural_result.is_some(),
                call.crash_continuations
                    .iter()
                    .map(|route| route.cause)
                    .collect::<Vec<_>>(),
                call.stored_plan_placements(CallingPolicy::Alpha).is_some(),
            ));
        }
        let call_result = alpha_result_passing(call.result_placement.as_ref())?;
        let mut max_stack_end = 0u64;
        for operand in &call.arguments {
            let home = match operand {
                Argument::Scalar { source, placement } => {
                    if self.is_wide_value(source.value) {
                        match owned_argument(placement)? {
                            OwnedArgPassing::IndirectCopy {
                                home,
                                byte_size: 16,
                            } => Some(home),
                            OwnedArgPassing::ZeroSized
                            | OwnedArgPassing::DirectWord { .. }
                            | OwnedArgPassing::IndirectCopy { .. } => {
                                return Err(
                                    "Alpha wide scalar argument requires 16-byte indirect copy"
                                        .into(),
                                );
                            }
                        }
                    } else {
                        Some(argument(placement)?)
                    }
                }
                Argument::Structural { target, .. } => match target.access {
                    StructuralAccess::Owned if target.shape.class == ValueClass::Integer => {
                        match owned_argument(&target.destination)? {
                            OwnedArgPassing::ZeroSized => None,
                            OwnedArgPassing::DirectWord { home, .. }
                            | OwnedArgPassing::IndirectCopy { home, .. } => Some(home),
                        }
                    }
                    StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow
                        if matches!(
                            target.shape.class,
                            ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                        ) =>
                    {
                        Some(borrowed_argument(&target.destination)?)
                    }
                    StructuralAccess::Owned
                    | StructuralAccess::SharedBorrow
                    | StructuralAccess::MutableBorrow
                    | StructuralAccess::WriteOnlyBorrow => None,
                },
            };
            if let Some(ArgHome::Stack(offset)) = home {
                let end = u64::from(offset)
                    .checked_add(WORD_BYTES)
                    .ok_or("Alpha outgoing stack argument offset overflow")?;
                max_stack_end = max_stack_end.max(end);
            }
        }
        let outgoing_stack_bytes = max_stack_end
            .checked_add(15)
            .map(|value| value & !15u64)
            .ok_or("Alpha outgoing stack area overflow")?;

        let mut writes = Vec::with_capacity(ALPHA_ARGUMENT_REGISTERS.len());
        let mut reg_staging_index = 0u8;
        let mut has_structural_args = false;
        let mut descriptor_cursor = 0usize;
        let mut copy_cursor = 0usize;
        let stage_outgoing = |selector: &mut Self,
                              home: ArgHome,
                              source: Register,
                              reg_index: &mut u8,
                              writes: &mut Vec<Instruction>|
         -> Result<(), String> {
            match home {
                ArgHome::Register(destination) => {
                    if usize::from(*reg_index) >= 256 - usize::from(FIRST_STAGING) {
                        return Err("Alpha staging register bank exhausted".into());
                    }
                    let staging = Fixed(FIRST_STAGING + *reg_index);
                    *reg_index += 1;
                    selector.code.push(Instruction::Mov(staging, source));
                    writes.push(Instruction::Mov(destination, staging));
                }
                ArgHome::Stack(offset) => {
                    // Place outgoing stack arguments in descending order below
                    // `FRAME + outgoing_stack_bytes` to match callee
                    // `IncomingStackAddress(offset)` (`R1 - frame_size - 8 - offset`).
                    let disp = outgoing_stack_bytes
                        .checked_sub(WORD_BYTES)
                        .and_then(|top| top.checked_sub(u64::from(offset)))
                        .ok_or("Alpha outgoing stack argument offset out of range")?;
                    selector.code.extend([
                        Instruction::Mov(TEMP1, source),
                        Instruction::Imm(SCRATCH, disp),
                        Instruction::Add(SCRATCH, FRAME),
                        Instruction::Store(SCRATCH, TEMP1),
                    ]);
                }
            }
            Ok(())
        };
        for operand in &call.arguments {
            match operand {
                Argument::Scalar { source, placement } => {
                    if self.is_wide_value(source.value) {
                        has_structural_args = true;
                        let OwnedArgPassing::IndirectCopy {
                            home,
                            byte_size: 16,
                        } = owned_argument(placement)?
                        else {
                            return Err(
                                "Alpha wide scalar argument requires 16-byte indirect copy".into(),
                            );
                        };
                        if copy_cursor + 2 > self.call_copy_words {
                            return Err("Alpha owned call copy scratch bank exhausted".into());
                        }
                        let dst_word = self.call_copy_base + copy_cursor;
                        copy_cursor += 2;
                        let src_word = self.wide_value_slot(source.value)?;
                        self.code.extend([
                            Instruction::LocalAddress(src_word),
                            Instruction::Load(TEMP2, SCRATCH),
                            Instruction::Add(SCRATCH, STRIDE),
                            Instruction::Load(TEMP3, SCRATCH),
                            Instruction::LocalAddress(dst_word),
                            Instruction::Store(SCRATCH, TEMP2),
                            Instruction::Mov(TEMP1, SCRATCH),
                            Instruction::Add(TEMP1, STRIDE),
                            Instruction::Store(TEMP1, TEMP3),
                        ]);
                        stage_outgoing(self, home, SCRATCH, &mut reg_staging_index, &mut writes)?;
                    } else {
                        let home = argument(placement)?;
                        stage_outgoing(
                            self,
                            home,
                            Value(source.value),
                            &mut reg_staging_index,
                            &mut writes,
                        )?;
                    }
                }
                Argument::Structural {
                    semantic,
                    target,
                    indices,
                } => {
                    has_structural_args = true;
                    if target.opened_referent.is_some() {
                        return Err(format!(
                            "Alpha does not support opened-referent structural argument {:?}",
                            semantic.place
                        ));
                    }
                    let resolve_arg_address = |selector: &mut Self| -> Result<(), String> {
                        if !semantic.path.is_empty() || !indices.is_empty() {
                            selector.resolve_local_path(semantic.place, &semantic.path, indices)?;
                        } else {
                            selector.local_address(semantic.place)?;
                            let deref_reference = selector
                                .place_type(semantic.place)
                                .ok()
                                .is_some_and(|root_type| {
                                    root_type != target.structural_type
                                        && selector.resolver.as_ref().is_some_and(|resolver| {
                                            resolver.declaration(root_type).ok().is_some_and(
                                                |decl| {
                                                    matches!(
                                                        decl.shape,
                                                        StructuralTypeShape::Reference { .. }
                                                    )
                                                },
                                            )
                                        })
                                });
                            if deref_reference {
                                selector.code.push(Instruction::Load(SCRATCH, SCRATCH));
                            }
                            if target.source_byte_offset != 0 {
                                selector.code.extend([
                                    Instruction::Imm(
                                        RIGHT_SCRATCH,
                                        u64::from(target.source_byte_offset),
                                    ),
                                    Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                                ]);
                            }
                        }
                        Ok(())
                    };
                    match target.access {
                        StructuralAccess::Owned if target.shape.class == ValueClass::Integer => {
                            match owned_argument(&target.destination)? {
                                OwnedArgPassing::ZeroSized => {}
                                OwnedArgPassing::DirectWord { home, byte_size } => {
                                    resolve_arg_address(self)?;
                                    self.load_packed_bytes_to(AUXILIARY, byte_size)?;
                                    stage_outgoing(
                                        self,
                                        home,
                                        AUXILIARY,
                                        &mut reg_staging_index,
                                        &mut writes,
                                    )?;
                                }
                                OwnedArgPassing::IndirectCopy { home, byte_size } => {
                                    let words = (byte_size as usize).div_ceil(WORD_BYTES as usize);
                                    if copy_cursor + words > self.call_copy_words {
                                        return Err(
                                            "Alpha owned call copy scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word = self.call_copy_base + copy_cursor;
                                    copy_cursor += words;
                                    resolve_arg_address(self)?;
                                    self.code.extend([
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Mov(TEMP1, SCRATCH),
                                    ]);
                                    self.emit_copy_ptr_bytes(byte_size);
                                    self.code.push(Instruction::LocalAddress(slot_word));
                                    stage_outgoing(
                                        self,
                                        home,
                                        SCRATCH,
                                        &mut reg_staging_index,
                                        &mut writes,
                                    )?;
                                }
                            }
                        }
                        StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow
                            if matches!(
                                target.shape.class,
                                ValueClass::BorrowedReference | ValueClass::BorrowedScalarReference
                            ) =>
                        {
                            if matches!(
                                target.access,
                                StructuralAccess::MutableBorrow | StructuralAccess::WriteOnlyBorrow
                            ) && self
                                .readonly_param_places
                                .binary_search(&semantic.place)
                                .is_ok()
                            {
                                return Err(
                                    "Alpha cannot pass a shared parameter as a mutable borrow"
                                        .into(),
                                );
                            }
                            let home = borrowed_argument(&target.destination)?;
                            if target.shape.class == ValueClass::BorrowedScalarReference {
                                if semantic.path.is_empty()
                                    && indices.is_empty()
                                    && self.is_scalar_ref_descriptor(semantic.place)
                                {
                                    self.local_address(semantic.place)?;
                                } else if self.try_resolve_scalar_ref_descriptor_prefix(
                                    semantic.place,
                                    &semantic.path,
                                    indices,
                                )? {
                                } else {
                                    let closed = if !semantic.path.is_empty() || !indices.is_empty()
                                    {
                                        let projected = self.resolve_local_path(
                                            semantic.place,
                                            &semantic.path,
                                            indices,
                                        )?;
                                        projected.leaf_scalar.ok_or(
                                            "Alpha borrowed scalar argument is not a scalar",
                                        )?
                                    } else {
                                        self.local_address(semantic.place)?;
                                        if target.source_byte_offset != 0 {
                                            self.code.extend([
                                                Instruction::Imm(
                                                    RIGHT_SCRATCH,
                                                    u64::from(target.source_byte_offset),
                                                ),
                                                Instruction::Add(SCRATCH, RIGHT_SCRATCH),
                                            ]);
                                        }
                                        self.scalar_type_for_place(semantic.place)?
                                    };
                                    let codec = scalar_codec_for_closed(closed)?;
                                    if descriptor_cursor >= self.call_descriptor_count {
                                        return Err(
                                            "Alpha call descriptor scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word =
                                        self.call_descriptor_base + descriptor_cursor * 2;
                                    descriptor_cursor += 1;
                                    self.code.extend([
                                        Instruction::Mov(TEMP1, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Store(SCRATCH, TEMP1),
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::Add(TEMP2, STRIDE),
                                        Instruction::Imm(AUXILIARY, codec),
                                        Instruction::Store(TEMP2, AUXILIARY),
                                    ]);
                                }
                            } else {
                                resolve_arg_address(self)?;
                                if let Some(length) = target.fixed_array_length {
                                    if descriptor_cursor >= self.call_descriptor_count {
                                        return Err(
                                            "Alpha call descriptor scratch bank exhausted".into()
                                        );
                                    }
                                    let slot_word =
                                        self.call_descriptor_base + descriptor_cursor * 2;
                                    descriptor_cursor += 1;
                                    self.code.extend([
                                        Instruction::Mov(TEMP1, SCRATCH),
                                        Instruction::LocalAddress(slot_word),
                                        Instruction::Store(SCRATCH, TEMP1),
                                        Instruction::Mov(TEMP2, SCRATCH),
                                        Instruction::Add(TEMP2, STRIDE),
                                        Instruction::Imm(AUXILIARY, length),
                                        Instruction::Store(TEMP2, AUXILIARY),
                                    ]);
                                }
                            }
                            stage_outgoing(
                                self,
                                home,
                                SCRATCH,
                                &mut reg_staging_index,
                                &mut writes,
                            )?;
                        }
                        StructuralAccess::Owned
                        | StructuralAccess::SharedBorrow
                        | StructuralAccess::MutableBorrow
                        | StructuralAccess::WriteOnlyBorrow => {
                            return Err(format!(
                                "Alpha cannot pass {:?} ({:?}) structural argument {:?}",
                                target.access, target.shape.class, semantic.place
                            ));
                        }
                    }
                }
            }
        }
        let indirect_callee_staging = if let Some(callee_value) = indirect_callee {
            if usize::from(reg_staging_index) >= 256 - usize::from(FIRST_STAGING) {
                return Err("Alpha staging register bank exhausted".into());
            }
            let staging = Fixed(FIRST_STAGING + reg_staging_index);
            self.code
                .push(Instruction::Mov(staging, Value(callee_value)));
            Some(staging)
        } else {
            None
        };
        self.code.extend(writes);
        let wide_scalar_result = result.filter(|&value| self.is_wide_value(value));
        if let Some(value) = wide_scalar_result {
            if !matches!(
                call_result,
                AlphaResultPassing::IndirectSret { byte_size: 16 }
            ) {
                return Err("Alpha wide scalar call result requires 16-byte sret".into());
            }
            let slot = self.wide_value_slot(value)?;
            self.code.extend([
                Instruction::LocalAddress(slot),
                Instruction::Mov(RESULT, SCRATCH),
            ]);
        } else if let Some(structural_result) = &call.structural_result
            && matches!(call_result, AlphaResultPassing::IndirectSret { .. })
        {
            self.local_address(structural_result.place)?;
            self.code.push(Instruction::Mov(RESULT, SCRATCH));
        }
        // Never tear down the caller frame before a call carrying borrowed
        // pointers, caller-owned indirect argument copies, outgoing stack
        // arguments, indirect dispatch, wide scalar sret, or structural results.
        let tail = direct_callee.is_some()
            && outgoing_stack_bytes == 0
            && !has_structural_args
            && wide_scalar_result.is_none()
            && call.structural_result.is_none()
            && match next {
                Some(Terminator::Return(returned)) => match returned.value {
                    Returned::Value { value, .. } => result == Some(value),
                    Returned::Unit => result.is_none(),
                    Returned::SharedDescriptor { .. }
                    | Returned::StructuralParameter { .. }
                    | Returned::Structural { .. } => false,
                },
                _ => false,
            };
        if let Some(callee) = direct_callee
            && tail
        {
            self.code.extend([
                Instruction::LeaveFrame,
                Instruction::Jump(Label::Function(callee)),
            ]);
        } else {
            if outgoing_stack_bytes != 0 {
                self.code.extend([
                    Instruction::Imm(SCRATCH, outgoing_stack_bytes),
                    Instruction::Add(FRAME, SCRATCH),
                ]);
            }
            if let Some(staging) = indirect_callee_staging {
                self.code.extend([
                    Instruction::Mov(AUXILIARY, staging),
                    Instruction::Call(Label::IndirectDispatch),
                ]);
            } else if let Some(callee) = direct_callee {
                self.code.push(Instruction::Call(Label::Function(callee)));
            }
            if outgoing_stack_bytes != 0 {
                self.code.extend([
                    Instruction::Imm(SCRATCH, outgoing_stack_bytes),
                    Instruction::Sub(FRAME, SCRATCH),
                ]);
            }
            if let Some(value) = result {
                if wide_scalar_result.is_none() {
                    self.code.push(Instruction::Mov(Value(value), RESULT));
                }
            } else if let Some(structural_result) = &call.structural_result
                && matches!(call_result, AlphaResultPassing::DirectWord { .. })
            {
                self.local_address(structural_result.place)?;
                self.code.push(Instruction::Store(SCRATCH, RESULT));
            }
        }
        Ok(())
    }
}

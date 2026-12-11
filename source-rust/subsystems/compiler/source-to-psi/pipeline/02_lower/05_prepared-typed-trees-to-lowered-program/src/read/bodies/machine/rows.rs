use super::*;
use crate::publication::identity as foreign;

impl<'t> Program<'t> {
    pub(in crate::read) fn next_identity(&self) -> Checked<MachineId> {
        Ok(MachineId::new(self.machine_rows.len() as u64 + 1)
            .expect("machine row count + 1 is nonzero"))
    }

    /// Reserve the machine before reading its signature. A clause can read
    /// another machine recursively, which must receive a later identity.
    /// The symbol and signature columns use the reserved row's identity.
    pub(in crate::read) fn reserve_row(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        let id = self.next_identity()?;
        self.machine_rows.push(ReservedMachineRow::default());
        self.symbols.push(symbol);
        if symbol.is_valid() {
            self.machines_by_symbol
                .entry(symbol.arena_index() as usize)
                .or_default()
                .push(id);
        }
        self.signatures.push(crate::body::Signature::unread());
        Ok(id)
    }

    /// Fills the row `reserve_row` reserved once the signature is read.
    pub(in crate::read) fn complete_row(&mut self, id: MachineId, row: MachineRow) -> Checked<()> {
        let lost = || foreign(id, "a read signature lost its reserved row");
        let reserved = self
            .machine_rows
            .get_mut(id)
            .filter(|row| !row.complete)
            .ok_or_else(lost)?;
        *self.signatures.get_mut(id).ok_or_else(lost)? = row.signature;
        *reserved = ReservedMachineRow {
            complete: true,
            context: row.context,
        };
        Ok(())
    }

    /// A refused signature leaves no row when its row is still the last.
    /// Otherwise machines its signature read hold later identities, so the
    /// row stays unread: lookups by symbol and `read_bodies` skip it, and the
    /// refusal already refuses the compilation.
    pub(in crate::read) fn abandon_row(&mut self, id: MachineId) {
        if self.machine_rows.len() as u64 != id.get() {
            return;
        }
        self.symbols.pop();
        self.signatures.pop();
        self.machine_rows.pop();
    }

    /// Reserves a row for `symbol`, reads it with `read` and fills it, or
    /// abandons it when `read` refuses.
    pub(in crate::read) fn read_row(
        &mut self,
        symbol: SymbolHandle,
        read: impl FnOnce(&mut Self, MachineId) -> Checked<MachineRow>,
    ) -> Checked<MachineId> {
        let id = self.reserve_row(symbol)?;
        match read(self, id) {
            Ok(row) => self.complete_row(id, row).map(|()| id),
            Err(refused) => {
                self.abandon_row(id);
                Err(refused)
            }
        }
    }

    /// A prepared selection that names a machine must have a declaration for its exact symbol.
    pub(in crate::read) fn required_machine(
        &self,
        id: MachineId,
        symbol: SymbolHandle,
        role: &str,
    ) -> Checked<&'t Machine> {
        self.typed.machine_by_symbol(symbol).ok_or_else(|| {
            foreign(
                id,
                format!("{role} {symbol:?} has no typed machine declaration"),
            )
        })
    }

    /// The typed-tree machine whose row `reserve_row` reserved at `id`.
    ///
    /// Only the row tables know which identities hold a row: a diagnostic
    /// identity taken from `next_identity`, or a row `abandon_row` removed,
    /// holds none. The reader refuses such an identity here rather than at
    /// each lookup.
    pub(crate) fn machine_symbol(&self, id: MachineId) -> Checked<SymbolHandle> {
        self.symbols.get(id).copied().ok_or_else(|| missing_row(id))
    }

    /// The signature in `id`'s reserved row: the placeholder until
    /// `complete_row` fills it (`row_is_read`), the read signature after.
    pub(crate) fn machine_signature(&self, id: MachineId) -> Checked<&crate::body::Signature> {
        self.signatures.get(id).ok_or_else(|| missing_row(id))
    }

    pub(crate) fn machine_context(&self, id: MachineId) -> Option<&MachineContext> {
        Some(&self.machine_rows.get(id)?.context)
    }

    /// The source names `complete_row` recorded in `id`'s reserved row.
    pub(crate) fn machine_names(&self, id: MachineId) -> Checked<&MachineNames> {
        self.machine_context(id)
            .map(|row| &row.names)
            .ok_or_else(|| missing_row(id))
    }

    pub(in crate::read) fn machine_names_mut(
        &mut self,
        id: MachineId,
    ) -> Option<&mut MachineNames> {
        Some(&mut self.machine_rows.get_mut(id)?.context.names)
    }

    /// Move the reader's names and value arguments into the published tables.
    pub(crate) fn publish_machine_rows(
        &mut self,
        elaboration: &mut terminal_check_tables::program::Elaboration,
    ) {
        elaboration.names = Default::default();
        elaboration.value_parameters = Default::default();
        elaboration.value_arguments = Default::default();
        for (id, row) in self.machine_rows.iter_mut() {
            // Content guarantees follow ordinary ones in the published contract.
            // Assemble their source text once from the final signature, then bind
            // every published guarantee obligation to its authored source span.
            if let Some(signature) = self.signatures.get(id)
                && !signature.content_ensures.is_empty()
            {
                row.context.names.ensures.extend(
                    signature
                        .content_ensures
                        .iter()
                        .map(|equation| equation.text.clone()),
                );
            }
            if !row.context.names.ensures.is_empty()
                && let Some(machine) = elaboration.module.machine(id)
                && let Some(sources) = elaboration.sources.get_mut(id)
            {
                for (guarantee, text) in machine.ensures.iter().zip(&row.context.names.ensures) {
                    if let Some(span) = text.source
                        && let Some(origin) = sources.obligations.get_mut(guarantee.obligation)
                    {
                        *origin = terminal_check_tables::program::SourceOrigin::of(span);
                    }
                }
            }
            elaboration
                .names
                .push(std::mem::take(&mut row.context.names));
            elaboration
                .value_parameters
                .push(row.context.value_parameters);
            elaboration
                .value_arguments
                .push(std::mem::take(&mut row.context.value_arguments));
        }
    }

    /// Whether `id` names a machine whose signature has been read.
    pub(crate) fn row_is_read(&self, id: MachineId) -> bool {
        self.machine_rows.get(id).is_some_and(|row| row.complete)
    }

    /// Checking a declaration does not call its bare name. A boundary
    /// conformer is checked under its declared slot, without publishing a
    /// direct entry that a source call could use.
    pub(in crate::read) fn subject_machine(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        let diagnostic = self.next_identity()?;
        let (declared, _) = self.declaration(diagnostic, symbol)?;
        if let Some((owner, requirement)) = self.conformer_requirement(diagnostic, declared)?
            && self
                .typed
                .trait_definition_by_symbol(owner)
                .is_some_and(|owner| owner.is_boundary)
        {
            return self.provider(symbol, owner, requirement.symbol);
        }
        self.machine(symbol)
    }

    /// An open law selected by a generic quotient is a root proved under the
    /// implementation's own type parameters. Calls to its body still require
    /// a selected application.
    pub(crate) fn mathematical_root(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        if self.unapplied_type_map_body(symbol) {
            let id = self.next_identity()?;
            self.read_machine(id, symbol, Reading::GenericEntry)
        } else {
            self.machine(symbol)
        }
    }

    /// The `MachineId` of a callee, reading its signature the first time.
    pub fn machine(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        let id = self.machine_inner(symbol)?;
        if self.reading_prepared_activation_body {
            self.retain_prepared_activation_body(id);
        }
        Ok(id)
    }

    fn machine_inner(&mut self, symbol: SymbolHandle) -> Checked<MachineId> {
        if !self.rigid
            && !self.mathematical
            && symbol.is_valid()
            && let Some(&id) = self
                .closed_machines_by_symbol
                .get(&(symbol.arena_index() as usize))
            && self.implementation_body != Some(id)
            && self.row_is_read(id)
        {
            return Ok(id);
        }
        if let Some((_, refusal)) = self
            .refused_signatures
            .iter()
            .find(|(declaration, _)| *declaration == symbol)
        {
            return Err(refusal.clone());
        }
        if self.unapplied_type_map_body(symbol) && !(self.rigid && self.symbols.is_empty()) {
            return Err(refuse_at(
                self.next_identity()?,
                Unserved::Machine("generic map body needs its complete selected application"),
            ));
        }
        let diagnostic = self.next_identity()?;
        let (declared, entry) = self.declaration(diagnostic, symbol)?;
        // A body that calls a generic mathematical machine at concrete
        // machines names a closed copy of it. Such a copy would be a second
        // proof of a law the generic machine proves once, and its contract
        // is not read; only a clause or a generic machine's citation passes
        // machines to it (`read::templates`).
        if self.mathematical && self.generic_mathematical_origin(declared.symbol).is_some() {
            return Err(crate::reject(
                diagnostic,
                self.declared_at(symbol),
                "body cannot call a generic mathematical machine at concrete machines",
            ));
        }
        if self.returns_float_meaning(entry.return_type) {
            return Err(crate::reject(
                diagnostic,
                self.declared_at(symbol),
                "proof-only FloatMeaning has no runtime ABI",
            ));
        }
        // The generic declaration is a proof subject. Source calls within its
        // body still need to go through the advertised boundary.
        let generic_subject =
            self.rigid && self.symbols.is_empty() && self.is_generic_template(declared);
        if !generic_subject
            && let Some((owner, requirement)) = self.conformer_requirement(diagnostic, declared)?
            && self
                .typed
                .trait_definition_by_symbol(owner)
                .is_some_and(|owner| owner.is_boundary)
        {
            return Err(self.boundary_conformer_call_refusal(
                diagnostic,
                declared,
                requirement.symbol,
                "named callee admission",
            ));
        }
        // An already discovered body keeps its existing machine identity.
        // A row whose signature is not read yet is not one.
        if symbol.is_valid()
            && let Some(candidates) = self
                .machines_by_symbol
                .get(&(symbol.arena_index() as usize))
        {
            let is_open_template = self.open_type_template(declared);
            for &id in candidates {
                if self.implementation_body != Some(id)
                    && self.symbols.get(id) == Some(&symbol)
                    && self.row_is_read(id)
                    && (!is_open_template
                        || self
                            .applied
                            .iter()
                            .any(|(read, _, caller)| *read == id && caller.is_none()))
                {
                    return Ok(id);
                }
            }
        }
        // Storage metadata may refer back to a previously checked predicate
        // helper. Its roster is closed to new machine declarations.
        if self.type_purpose == crate::read::storage_metadata::TypePurpose::StorageDescription {
            return Err(foreign(
                diagnostic,
                "machine admission after storage metadata",
            ));
        }
        let id = diagnostic;
        let alternative = if self.symbols.is_empty() {
            self.alternative.clone()
        } else {
            None
        };
        let reading = match alternative {
            Some(alternative) => {
                let parameters = self.typed.machine_type_parameters(declared);
                if alternative.arguments.len() != parameters.len() {
                    return Err(foreign(
                        id,
                        "static alternative lost its complete binder roster",
                    ));
                }
                Reading::Alternative(
                    alternative
                        .arguments
                        .into_iter()
                        .enumerate()
                        .filter(|(position, _)| {
                            parameters[*position].kind
                                == crate::source_state::data::TypeParameterKind::Type
                        })
                        .map(|(position, argument)| match argument {
                            crate::read::AlternativeArgument::Written(argument) => {
                                if crate::source_state::domain::index_argument_is_closed(
                                    self.typed, argument,
                                ) {
                                    self.value_type(id, argument).map(AlternativeValue::Value)
                                } else {
                                    Ok(AlternativeValue::Source(argument))
                                }
                            }
                            crate::read::AlternativeArgument::Rigid => {
                                Ok(AlternativeValue::Value(ValueType::Rigid(
                                    terminal_check_tables::values::RigidType(position as u32),
                                )))
                            }
                            crate::read::AlternativeArgument::CarrierFamily(family) => {
                                Ok(AlternativeValue::CarrierFamily(family))
                            }
                        })
                        .collect::<Checked<_>>()?,
                )
            }
            None if self.rigid && self.symbols.is_empty() => Reading::GenericEntry,
            // A mathematical machine generic over machines is read once,
            // with its parameters left open (`templates`). So is a theorem
            // over indexed data, whatever types the data is at (`families`).
            None if self.mathematical_template(declared)
                || self.open_type_template(declared)
                || (self.mathematical && self.is_family_theorem(declared)) =>
            {
                Reading::GenericEntry
            }
            _ => Reading::Closed,
        };
        let is_closed = matches!(reading, Reading::Closed);
        let id = self.read_machine(id, symbol, reading)?;
        if is_closed && !self.rigid && !self.mathematical && symbol.is_valid() {
            self.closed_machines_by_symbol
                .entry(symbol.arena_index() as usize)
                .or_insert(id);
        }
        Ok(id)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_state::TypedTrees;
    use terminal_check_tables::RefusalReason;

    #[test]
    fn missing_rows_and_required_machines_report_foreign_identity() {
        let typed = TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let id = MachineId::new(1).expect("1 is nonzero");
        let missing = program
            .complete_row(
                id,
                MachineRow {
                    signature: crate::body::Signature::unread(),
                    context: MachineContext::default(),
                },
            )
            .expect_err("completing an unreserved row must refuse");
        assert_eq!(missing.reason, RefusalReason::ForeignIdentity);

        let absent = program
            .required_machine(id, SymbolHandle::invalid(), "callee")
            .expect_err("absent typed machine must refuse");
        assert_eq!(absent.reason, RefusalReason::ForeignIdentity);
    }
}

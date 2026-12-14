//! Form static schemas in their own binder scope and retain each exact
//! required/supplied question. A named map grants no evidence by itself.

use crate::source_state::signature::StateSignature;
use crate::source_state::trait_definition::{
    AppliedTraitScope, Conformance, ConformanceRow, TraitDefinition,
};
use semantic_vocabulary::MachineId;
use symbols::SymbolHandle;
use terminal_check_tables::Checked;

use crate::body::ValueType;
use crate::callables::static_contracts::{
    SourceConformance, SourceImplementation, SourceSchema, SourceSchemaRequirement,
    SourceServiceCeiling, StaticProviderCandidate, StaticSourceEnvelope,
};
use crate::publication::identity as foreign;
use crate::read::{Program, services};

fn key(symbol: SymbolHandle) -> (u32, u32) {
    (symbol.arena_index(), symbol.generation())
}

fn declaration_origin(
    typed: &crate::source_state::TypedTrees,
    symbol: SymbolHandle,
) -> crate::SourceOrigin {
    typed
        .symbols
        .symbol_provenance_source_span(symbol)
        .or_else(|| typed.symbols.symbol_source_span(symbol))
        .map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            crate::SourceOrigin::of,
        )
}

fn inherited_scopes_refusal(
    context: MachineId,
    diagnostic: diagnostics::Diagnostic,
) -> crate::Refusal {
    if diagnostic.message.contains("inherited declaration cycle")
        || diagnostic
            .message
            .contains("inherited with different applications")
    {
        let origin = diagnostic.source_span.map_or(
            crate::SourceOrigin::Unpositioned(crate::Unpositioned::SpanAbsent),
            crate::SourceOrigin::of,
        );
        crate::reject(context, origin, diagnostic.message)
    } else {
        foreign(context, diagnostic.message)
    }
}

/// The same requirement arguments as lowered values and as written source
/// types. A record application needs the latter to retain its exact identity.
#[derive(Clone)]
pub(in crate::read) struct RequirementTypeScope {
    pub(in crate::read) values: Vec<(SymbolHandle, ValueType)>,
    pub(in crate::read) source: std::sync::Arc<crate::source_state::SourceTypeScope>,
}

/// Pair every selected row with the declaration and arguments that own its public contract.
struct ImplementationMember<'program, 'row> {
    receiver: AppliedTraitScope<'program>,
    requirement: &'program StateSignature,
    row: &'row ConformanceRow,
}

const REQUIREMENT_TABLE_INLINE_LIMIT: usize = 16;

fn symbol_pair_hash(symbol_pair: (u32, u32)) -> u64 {
    let packed = ((symbol_pair.0 as u64) << 32) | (symbol_pair.1 as u64);
    std::hash::BuildHasher::hash_one(&arena::BuildIndexHasher, packed)
}

struct RequirementTable<V> {
    entries: Vec<((u32, u32), Option<V>)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl<V> Default for RequirementTable<V> {
    fn default() -> Self {
        Self {
            entries: Vec::new(),
            slots: None,
        }
    }
}

impl<V> RequirementTable<V> {
    fn len(&self) -> usize {
        self.entries.len()
    }

    fn find_entry(&self, requirement_key: (u32, u32)) -> Option<usize> {
        let Some(slots) = self.slots.as_deref() else {
            return self
                .entries
                .iter()
                .position(|(existing_key, _)| *existing_key == requirement_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (symbol_pair_hash(requirement_key) as usize) & slot_mask;
        loop {
            let entry_index = slots[slot_position]?;
            if self.entries[entry_index].0 == requirement_key {
                return Some(entry_index);
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, (requirement_key, _)) in self.entries.iter().enumerate() {
            let mut slot_position = (symbol_pair_hash(*requirement_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn insert_unique(&mut self, requirement_key: (u32, u32), value: V) -> bool {
        if self.find_entry(requirement_key).is_some() {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push((requirement_key, Some(value)));
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (symbol_pair_hash(requirement_key) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > REQUIREMENT_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }

    fn take(&mut self, requirement_key: (u32, u32)) -> Option<V> {
        let entry_index = self.find_entry(requirement_key)?;
        self.entries[entry_index].1.take()
    }
}

fn implementation_members<'program, 'row>(
    typed: &'program crate::source_state::TypedTrees,
    context: MachineId,
    declaration: &'row Conformance,
    application: AppliedTraitScope<'program>,
) -> Checked<Vec<ImplementationMember<'program, 'row>>> {
    let receivers =
        crate::source_state::service_declarations::projection::inherited_scopes(typed, application)
            .map_err(|diagnostic| inherited_scopes_refusal(context, diagnostic))?;
    let mut requirements = RequirementTable::default();
    for receiver in &receivers {
        for signature in typed.trait_machine_signatures(receiver.declaration) {
            let requirement_key = (
                signature.symbol.arena_index(),
                signature.symbol.generation(),
            );
            if !requirements.insert_unique(requirement_key, (receiver, signature)) {
                return Err(foreign(
                    context,
                    "two declarations claim the same implementation requirement",
                ));
            }
        }
    }
    if declaration.rows.len() != requirements.len() {
        return Err(foreign(
            context,
            "implementation rows do not cover the complete schema",
        ));
    }
    declaration
        .rows
        .iter()
        .map(|row| {
            let requirement_key = (row.requirement.arena_index(), row.requirement.generation());
            let (receiver, requirement) = requirements
                .take(requirement_key)
                .filter(|(owner, _)| owner.declaration.symbol == row.declaring_trait)
                .ok_or_else(|| {
                    foreign(
                        context,
                        "implementation row repeats or changes an exact declaring requirement",
                    )
                })?;
            if row.source
                == crate::source_state::trait_definition::ConformanceRowSource::TraitDefault
                && !requirement.is_default
            {
                return Err(foreign(context, "selected requirement has no default body"));
            }
            Ok(ImplementationMember {
                receiver: receiver.clone(),
                requirement,
                row,
            })
        })
        .collect()
}

impl<'program> Program<'program> {
    /// An applied header has already substituted the trait's arguments.
    pub(in crate::read) fn checked_as_template(&self, signature: &StateSignature) -> bool {
        self.requires_template(signature, &[])
    }

    /// An open schema has no scalar inputs. A requirement with storage
    /// sized by a trait or method parameter needs its own check form,
    /// which binds both sets of inputs before reading the signature.
    fn requires_template(&self, signature: &StateSignature, trait_values: &[SymbolHandle]) -> bool {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::types::{FixedArrayLength, TypeReferenceNode};

        let typed = self.typed;
        let parameters = typed.state_signature_type_parameters(signature);
        if !signature.lifetime_parameters.is_empty()
            || parameters
                .iter()
                .any(|parameter| parameter.kind == TypeParameterKind::Type)
        {
            return true;
        }
        let binders = parameters
            .iter()
            .filter(|parameter| parameter.kind.is_const_or_value())
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>();
        if binders.is_empty() && trait_values.is_empty() {
            return false;
        }
        let types = &typed.type_reference_table;
        // A binder can also depend on an earlier input, as in
        // `const N: u64, const Bytes: [u8; N]`. Its storage belongs to
        // the same check form as an ordinary formal sized by N.
        let mut pending = typed
            .state_parameters
            .span_or_empty(signature.parameters)
            .iter()
            .map(|formal| formal.type_reference)
            .chain(std::iter::once(signature.return_type))
            .chain(
                parameters
                    .iter()
                    .filter_map(|parameter| match parameter.kind {
                        TypeParameterKind::Const { type_reference }
                        | TypeParameterKind::Value { type_reference } => Some(type_reference),
                        _ => None,
                    }),
            )
            .collect::<Vec<_>>();
        // Several formals and binders can share one type reference.
        let mut visited = VisitedHandleSet::default();
        while let Some(reference) = pending.pop() {
            if !types.contains_type_reference(reference) || !visited.insert(reference) {
                continue;
            }
            match types.type_reference(reference) {
                TypeReferenceNode::FixedArray {
                    element_type,
                    length,
                } => {
                    if let FixedArrayLength::ConstParameter { symbol, .. } = length
                        && (binders.contains(symbol) || trait_values.contains(symbol))
                    {
                        return true;
                    }
                    // An open expression needs an input and its defining
                    // equation. Closed lengths already have a value or recipe.
                    if matches!(length, FixedArrayLength::Expression(_))
                        && typed.declared_array_extent(reference).is_none()
                    {
                        return true;
                    }
                    pending.push(*element_type);
                }
                TypeReferenceNode::Slice { element_type } => pending.push(*element_type),
                TypeReferenceNode::Reference { referee, .. } => pending.push(*referee),
                TypeReferenceNode::Constrained { base_type, .. } => pending.push(*base_type),
                TypeReferenceNode::Generic { .. }
                    if typed.type_reference_mentions_any(reference, &binders) =>
                {
                    return true;
                }
                _ => {}
            }
        }
        false
    }

    /// An applied data type with a rigid argument needs a storage row for
    /// that argument. Only the trait's own check form owns its binder.
    fn schema_needs_parameter_storage(
        &self,
        reference: crate::source_state::types::TypeReferenceHandle,
        binders: &[SymbolHandle],
    ) -> bool {
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let mut current = reference;
        for _ in 0..typed.type_reference_table.type_reference_count() {
            if !typed.contains_type_reference(current) {
                return false;
            }
            match typed.type_reference_table.type_reference(current) {
                TypeReferenceNode::Generic { .. } => {
                    return typed.type_reference_mentions_any(current, binders);
                }
                TypeReferenceNode::Reference { referee, .. } => current = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => current = *base_type,
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => current = *element_type,
                _ => return false,
            }
        }
        false
    }

    /// A formal or result whose own carrier (unwrapping references,
    /// constraints, arrays, and slices) is a rigid type parameter of the
    /// enclosing trait cannot have scalar or value clauses lowered before
    /// instantiation. Contrast `Payload in Tagged<Value>`, whose carrier is
    /// concrete `Payload` and whose rigid parameter appears only in a domain
    /// index.
    fn schema_has_rigid_carrier(
        &self,
        reference: crate::source_state::types::TypeReferenceHandle,
        binders: &[SymbolHandle],
    ) -> bool {
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let mut current = reference;
        for _ in 0..typed.type_reference_table.type_reference_count() {
            if !typed.contains_type_reference(current) {
                return false;
            }
            match typed.type_reference_table.type_reference(current) {
                TypeReferenceNode::Named { symbol, .. } => return binders.contains(symbol),
                TypeReferenceNode::Reference { referee, .. } => current = *referee,
                TypeReferenceNode::Constrained { base_type, .. } => current = *base_type,
                TypeReferenceNode::FixedArray { element_type, .. }
                | TypeReferenceNode::Slice { element_type } => current = *element_type,
                _ => return false,
            }
        }
        false
    }

    pub(in crate::read) fn static_envelope(
        &self,
        context: MachineId,
        signature: &StateSignature,
        boundary: bool,
    ) -> Checked<StaticSourceEnvelope> {
        let written =
            crate::publication::reach::has_authored_ceiling(self.typed, context, signature.symbol)?;
        let service_reach = if written {
            if signature.service_reach_is_installation_bound && !boundary {
                return Err(crate::reject(
                    context,
                    declaration_origin(self.typed, signature.symbol),
                    "static service ceiling is bound to an unresolved installation",
                ));
            }
            // A boundary schema checks the finite upper bound here. Its
            // boundary declaration retains the installation-bound row until
            // selection substitutes the exact provider reach.
            SourceServiceCeiling::Closed(services::finite_reach(
                self.typed,
                context,
                signature.service_reach_row,
            )?)
        } else if boundary {
            return Err(crate::reject(
                context,
                declaration_origin(self.typed, signature.symbol),
                "boundary requirement has no authored finite service ceiling",
            ));
        } else {
            SourceServiceCeiling::Open
        };
        let authored = self
            .typed
            .signature_invokes
            .span(signature.invokes)
            .ok_or_else(|| foreign(context, "static invocation ceiling has a stale span"))?;
        let parameters = self
            .typed
            .state_parameters
            .span(signature.parameters)
            .ok_or_else(|| foreign(context, "static signature has a stale formal span"))?;
        Ok(StaticSourceEnvelope {
            service_reach,
            invocations: services::invocations(self.typed, context, authored, parameters)?,
            suspends: signature.suspends,
            blocks: signature.blocks,
            termination: services::termination(context, &signature.termination_guarantee)?,
        })
    }

    pub(in crate::read) fn trait_declaration(
        &mut self,
        context: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<bool> {
        let typed = self.typed;
        let Some(declaration) = typed.trait_definition_by_symbol(symbol) else {
            return Ok(false);
        };
        if declaration.is_boundary {
            return Ok(false);
        }
        self.read_trait_schema(context, declaration)
    }

    pub(in crate::read) fn boundary_trait_declaration(
        &mut self,
        context: MachineId,
        declaration: &TraitDefinition,
    ) -> Checked<()> {
        if !declaration.is_boundary {
            return Err(foreign(context, "boundary schema names an ordinary trait"));
        }
        self.read_trait_schema(context, declaration).map(|_| ())
    }

    /// A generic schema is checked as authored, but has no bare runtime
    /// service identity. Its closed requirements publish the applied services.
    pub(in crate::read) fn claim_boundary_trait(
        &mut self,
        context: MachineId,
        declaration: &'program TraitDefinition,
    ) -> Checked<()> {
        self.boundary_trait_declaration(context, declaration)?;
        if declaration.type_parameters.is_empty() && declaration.lifetime_parameters.is_empty() {
            self.declared_service(context, declaration)?;
        }
        Ok(())
    }

    pub(in crate::read) fn read_trait_schema(
        &mut self,
        context: MachineId,
        declaration: &TraitDefinition,
    ) -> Checked<bool> {
        let typed = self.typed;
        let symbol = declaration.symbol;
        self.admitted_declarations.include(symbol);
        let position = match self
            .static_contracts
            .schemas
            .binary_search_by_key(&key(symbol), |schema| key(schema.declaration))
        {
            Ok(_) => return Ok(true),
            Err(position) => position,
        };
        if declaration.is_boundary {
            schema_local_shape(typed, context, declaration)?;
            if !declaration.requires.is_empty() {
                // A schema owns an open telescope. Closed calls independently
                // project the same parent edges under their actual arguments.
                let scope = AppliedTraitScope::abstract_scope(declaration);
                if declaration.type_parameters.is_empty()
                    && declaration.lifetime_parameters.is_empty()
                {
                    self.require_boundary_parent_contract(context, &scope)?;
                } else {
                    Self::check_boundary_parents(typed, context, &scope)?;
                }
            }
        } else {
            schema_shape(typed, context, declaration)?;
        }
        let parameters = typed
            .data_type_parameters
            .span(declaration.type_parameters)
            .ok_or_else(|| foreign(context, "trait has a stale generic telescope"))?;
        let values = parameters
            .iter()
            .enumerate()
            // An implementation binder is its declared record value, not a type.
            .filter(|(_, parameter)| {
                parameter.kind == crate::source_state::data::TypeParameterKind::Type
            })
            .map(|(ordinal, parameter)| {
                Ok((
                    parameter.symbol,
                    ValueType::Rigid(terminal_check_tables::values::RigidType(
                        u32::try_from(ordinal).map_err(|_| {
                            foreign(context, "trait type telescope exceeds its ordinal width")
                        })?,
                    )),
                ))
            })
            .collect::<Checked<Vec<_>>>()?;
        let owns_binders = values.iter().all(|(symbol, value)| {
            matches!(value, ValueType::Rigid(rigid)
                if self.generic_binders.get(rigid.0 as usize) == Some(symbol))
        });
        let rigid_parameters = values.iter().map(|(binder, _)| *binder).collect();
        let scope = RequirementTypeScope {
            values,
            source: std::sync::Arc::new(crate::source_state::SourceTypeScope {
                rigid_parameters,
                ..Default::default()
            }),
        };
        let signatures = typed
            .trait_machine_signatures
            .span(declaration.machines)
            .ok_or_else(|| foreign(context, "trait has a stale requirement span"))?;
        let trait_values = parameters
            .iter()
            .filter(|parameter| parameter.kind.is_const_or_value())
            .map(|parameter| parameter.symbol)
            .collect::<Vec<_>>();
        let has_const_parameters = !trait_values.is_empty();
        let has_evidence_binders = parameters.iter().any(|parameter| {
            parameter.kind == crate::source_state::data::TypeParameterKind::Implementation
        });
        let mut requirements = Vec::with_capacity(signatures.len());
        let mut symbols = Vec::with_capacity(signatures.len());
        for signature in signatures {
            if !typed.symbols.symbols().nodes().is_valid(signature.symbol)
                || symbols.contains(&signature.symbol)
            {
                return Err(foreign(
                    context,
                    "trait repeats or loses an exact requirement declaration",
                ));
            }
            self.served(context, signature.symbol)?;
            symbols.push(signature.symbol);
            let formals = typed
                .state_parameters
                .span(signature.parameters)
                .ok_or_else(|| {
                    foreign(context, "schema requirement has a stale formal telescope")
                })?;
            if formals.iter().any(|formal| {
                !typed.symbols.symbols().nodes().is_valid(formal.symbol)
                    || typed.symbols.get(formal.symbol).parent != signature.symbol
            }) {
                return Err(foreign(
                    context,
                    "schema requirement borrows another declaration's formal scope",
                ));
            }
            validate_references(
                typed,
                context,
                signature,
                parameters
                    .iter()
                    .chain(typed.state_signature_type_parameters(signature))
                    .map(|parameter| parameter.symbol)
                    .collect(),
            )?;
            // generics.md, "Publication and assumptions": a requirement with
            // binders of its own is a template. Its open signature is checked
            // once in its own check form, never in this module, whose uses are
            // requirement instances at their actual arguments and regions.
            // Likewise, a trait schema requirement whose clauses depend on
            // the trait's implementation parameters or rigid
            // type-parameter formals/results cannot be lowered uninstantiated
            // here (a law calling through an evidence binder names no
            // implementation until the trait is applied); its
            // concrete applied requirement instances carry the substituted
            // contracts. When the rigid parameter appears only inside a
            // concrete carrier's domain index (such as `Payload in
            // Tagged<Value>`), the trait's own check form holds that parameter
            // rigid and reads the requirement once so package review has the
            // declaration to compare against. When a formal or result itself
            // has a bare rigid carrier (such as `left: Value` with
            // `requires 0 <= left`), its clauses still wait for closed
            // applications. A requirement over its trait's value binders
            // checks its clauses in its own bodyless form, which also supplies
            // package review with the original, unapplied contract.
            let has_clauses = !signature.contracts.is_empty();
            let formal_or_result_is_rigid = !scope.source.rigid_parameters.is_empty()
                && formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .chain([signature.return_type])
                    .any(|reference| {
                        typed.type_reference_mentions_any(reference, &scope.source.rigid_parameters)
                    });
            let formal_or_result_has_rigid_carrier = !scope.source.rigid_parameters.is_empty()
                && formals
                    .iter()
                    .map(|formal| formal.type_reference)
                    .chain([signature.return_type])
                    .any(|reference| {
                        self.schema_has_rigid_carrier(reference, &scope.source.rigid_parameters)
                    });
            let has_own_const_parameters = typed
                .state_signature_type_parameters(signature)
                .iter()
                .any(|parameter| parameter.kind.is_const_or_value());
            let template = if self.requires_template(signature, &trait_values)
                || (has_own_const_parameters && has_clauses)
                || (!declaration.lifetime_parameters.is_empty() && !has_const_parameters)
            {
                Some(signature.symbol)
            } else if (has_evidence_binders && has_clauses)
                || (formal_or_result_has_rigid_carrier && has_clauses)
                || (formal_or_result_is_rigid && has_clauses && !(owns_binders && self.rigid))
                || !declaration.lifetime_parameters.is_empty()
                || (!owns_binders
                    && formals
                        .iter()
                        .map(|formal| formal.type_reference)
                        .chain([signature.return_type])
                        .any(|reference| {
                            self.schema_needs_parameter_storage(
                                reference,
                                &scope.source.rigid_parameters,
                            )
                        }))
            {
                Some(declaration.symbol)
            } else if has_const_parameters && has_clauses {
                Some(signature.symbol)
            } else {
                None
            };
            if let Some(template) = template {
                self.record_generic_template(template);
                requirements.push(SourceSchemaRequirement {
                    instance: None,
                    declaration: signature.symbol,
                    abstract_types: 0,
                    signature: None,
                    envelope: self.static_envelope(context, signature, declaration.is_boundary)?,
                });
                continue;
            }
            let lowered = self.static_requirement_signature(
                context,
                signature,
                scope.clone(),
                declaration.is_boundary,
                true,
            )?;
            let abstract_types = lowered
                .parameters
                .iter()
                .chain(lowered.result.iter())
                .filter_map(|value| match value {
                    ValueType::Rigid(rigid) => Some(rigid.0),
                    _ => None,
                })
                .max()
                .map_or(Ok(0), |last| {
                    last.checked_add(1).ok_or_else(|| {
                        foreign(context, "abstract type namespace exceeds its ordinal width")
                    })
                })?;
            let envelope = self.static_envelope(context, signature, declaration.is_boundary)?;
            // Abstract schemas retain their logical carriers. A closed
            // declaration also publishes its ordinary Terminal contract,
            // without manufacturing a body or an executable entry.
            if declaration.type_parameters.is_empty()
                && declaration.lifetime_parameters.is_empty()
                && signature.type_parameters.is_empty()
                && abstract_types == 0
                && matches!(&envelope.service_reach, SourceServiceCeiling::Closed(_))
            {
                let complete = self.signature_envelope(context, signature)?;
                self.declarations.push(crate::read::DeclarationContract {
                    signature: lowered.clone(),
                    source: signature,
                    envelope: complete,
                    selection: None,
                });
            }
            if formal_or_result_is_rigid && has_clauses && owns_binders && self.rigid {
                self.owned_schema_requirements.push(signature.symbol);
            }
            requirements.push(SourceSchemaRequirement {
                instance: None,
                declaration: signature.symbol,
                abstract_types,
                signature: Some(lowered),
                envelope,
            });
        }
        self.static_contracts.schemas.insert(
            position,
            SourceSchema {
                declaration: symbol,
                requirements,
                bindings: Vec::new(),
            },
        );
        let parents = AppliedTraitScope::abstract_scope(declaration)
            .parent_scopes(typed)
            .map_err(|reason| foreign(context, reason))?;
        for parent in parents {
            self.read_trait_schema(context, parent.declaration)?;
        }
        Ok(true)
    }

    pub(in crate::read) fn require_boundary_parent_contract(
        &mut self,
        context: MachineId,
        scope: &AppliedTraitScope<'_>,
    ) -> Checked<()> {
        if Self::check_boundary_parents(self.typed, context, scope)? {
            let environment = scope.environment();
            self.record_boundary_parent_contract(
                scope.declaration.symbol,
                scope.argument_owner,
                environment,
            );
        }
        Ok(())
    }

    /// A schema can check its inheritance with open parameters. Calling
    /// policies are issued for the receiving application when it is supplied.
    pub(in crate::read) fn check_boundary_parents(
        typed: &crate::source_state::TypedTrees,
        context: MachineId,
        scope: &AppliedTraitScope<'_>,
    ) -> Checked<bool> {
        if !scope.declaration.is_boundary {
            return Err(foreign(
                context,
                "boundary parent contract has no boundary owner",
            ));
        }
        // Boundary parents keep their callable declarations in their own
        // schemas. Validate each actual application here; the calling-policy
        // owner projects the interface and checks completed ordinary parents.
        let scopes = crate::source_state::service_declarations::projection::inherited_scopes(
            typed,
            scope.clone(),
        )
        .map_err(|diagnostic| inherited_scopes_refusal(context, diagnostic))?;
        let mut needs_contract_owner = false;
        for view in &scopes {
            if !view.declaration.is_boundary {
                needs_contract_owner = true;
                if view
                    .parent_scopes(typed)
                    .map_err(|reason| foreign(context, reason))?
                    .iter()
                    .any(|parent| parent.declaration.is_boundary)
                {
                    return Err(foreign(
                        context,
                        "ordinary contract trait inherits a boundary service",
                    ));
                }
                for signature in typed.trait_machine_signatures(view.declaration) {
                    if let Err(missing) = typed.requirement_has_closed_boundary_contract(signature)
                    {
                        let span = typed
                            .symbols
                            .symbol_provenance_source_span(scope.declaration.symbol)
                            .unwrap_or_default();
                        return Err(crate::reject(
                            context,
                            crate::SourceOrigin::of(span),
                            format!(
                                "boundary trait `{}` inherits ordinary requirement `{}::{}` which {missing}",
                                scope.declaration.name.as_str(),
                                view.declaration.name.as_str(),
                                signature.name.as_str(),
                            ),
                        ));
                    }
                }
            } else if view.declaration.symbol != scope.declaration.symbol {
                // Each parent keeps its own schema. Authenticate its supplied
                // types in that parent's application before the existing
                // service and Calling owners retain the inherited questions.
                let signatures = typed.trait_machine_signatures(view.declaration);
                if !signatures.is_empty() {
                    // The complete inherited callable surface still owes the
                    // exact selected contract owner before publication.
                    needs_contract_owner = true;
                }
                for signature in signatures {
                    typed
                        .requirement_definition_types(view, signature)
                        .ok_or_else(|| foreign(
                            context,
                            "inherited boundary call lost its complete declared parameter and result types",
                        ))?;
                }
            }
        }
        Ok(needs_contract_owner)
    }

    pub(in crate::read) fn prepare_inherited_boundary_contracts(
        &mut self,
        context: MachineId,
        root: &AppliedTraitScope<'_>,
        selected_calling: Option<SymbolHandle>,
        calling_vocabulary: &[(&TraitDefinition, &TraitDefinition)],
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        let typed = self.typed;
        let defect = |reason| foreign(context, reason);
        let scopes = crate::source_state::service_declarations::projection::inherited_scopes(
            typed,
            root.clone(),
        )
        .map_err(|diagnostic| inherited_scopes_refusal(context, diagnostic))?;
        for parent in scopes.iter().skip(1) {
            let declaration = parent.declaration;
            if declaration.is_boundary {
                // Calling checks its selected headers separately. In a plain
                // service, the declaring boundary owns each inherited contract.
                if selected_calling.is_none() && !declaration.machines.is_empty() {
                    self.boundary_trait_declaration(context, declaration)?;
                    let schema = self
                        .static_contracts
                        .schemas
                        .iter()
                        .find(|schema| schema.declaration == declaration.symbol)
                        .ok_or_else(|| defect("inherited service lost its admitted declaration"))?;
                    for requirement in typed.trait_machine_signatures(declaration) {
                        let header = typed
                            .applied_callable_signature(parent, requirement.symbol)
                            .or_else(|| {
                                parent
                                    .keeps_declared_signatures(typed)
                                    .then_some(requirement)
                            })
                            .ok_or_else(|| {
                                defect("inherited boundary call has no complete applied header")
                            })?;
                        if !schema
                            .requirements
                            .iter()
                            .any(|row| row.declaration == header.symbol)
                        {
                            return Err(defect(
                                "inherited call is absent from the declaring service's contract",
                            ));
                        }
                    }
                }
                continue;
            }
            if !declaration.machines.is_empty() {
                for requirement in typed.trait_machine_signatures(declaration) {
                    self.require_closed_callable(context, requirement, "boundary requirement")?;
                }
            }
            if Some(declaration.symbol) == selected_calling {
                continue;
            }
            if calling_vocabulary
                .iter()
                .any(|(calling, _)| calling.symbol == declaration.symbol)
            {
                return Err(crate::read::unavailable(
                    context,
                    "inherited Calling has no prepared policy",
                ));
            }
            self.read_trait_schema(context, declaration)?;
            // The service schema retains this exact parent application. Its
            // selected implementations still owe their own conformance proofs.
            for parameter in typed.trait_type_parameters(declaration) {
                let is_implementation_binder = match parameter.kind {
                    TypeParameterKind::Implementation => true,
                    TypeParameterKind::Const { type_reference } => typed
                        .static_record_schema(type_reference, declaration.symbol)
                        .is_some(),
                    _ => false,
                };
                if is_implementation_binder {
                    let selected = parent
                        .named_implementation_argument(typed, parameter.symbol)
                        .map_err(defect)?;
                    let formed = if let Some(capture) = selected.capture {
                        let record = &typed
                            .captured_machine_applications
                            .get(capture)
                            .conformance_application;
                        let identity = std::str::from_utf8(record.identity_encoding.as_ref())
                            .map_err(|_| {
                                defect("boundary parent capture has non-UTF-8 application identity")
                            })?;
                        self.applied_conformance_declaration(
                            context,
                            selected.conformance.symbol,
                            Some((record, identity)),
                        )?
                    } else {
                        self.conformance_declaration(context, selected.conformance.symbol)?
                    };
                    if !formed {
                        return Err(defect(
                            "boundary parent argument lost its implementation declaration",
                        ));
                    }
                }
            }
        }
        Ok(())
    }

    /// Whether a subject implementation is generic: it declares its own
    /// parameters, or one of its rows selects a machine that is checked as a
    /// generic template (`is_generic_template`). Such an implementation has no
    /// closed static conformance question to form.
    pub(in crate::read) fn is_generic_conformance(
        &self,
        declaration: &crate::source_state::trait_definition::Conformance,
    ) -> bool {
        let typed = self.typed;
        !declaration.type_parameters.is_empty()
            || !declaration.lifetime_parameters.is_empty()
            || !declaration.trait_lifetime_arguments.is_empty()
            || declaration.rows.iter().any(|row| {
                typed
                    .machine_by_symbol(row.realization_machine)
                    .is_some_and(|machine| self.is_generic_template(machine))
            })
    }

    /// A generic subject implementation is checked the way a generic machine
    /// is: once, as written. Each row owes one refinement witness, whose
    /// implementation is the row's machine read as its own generic template
    /// (`subject_declarations` sends that machine to `generic_templates`).
    /// The witness checks that the machine refines the requirement for every
    /// application (generics.md: "Bodies are checked against their declared
    /// requirements; a concrete selection cannot silently strengthen the
    /// generic API").
    ///
    /// A type parameter stays abstract and a supported const parameter keeps
    /// its declared carrier, just as it does in an ordinary generic machine.
    pub(in crate::read) fn generic_conformance_witnesses(
        &mut self,
        context: MachineId,
        declaration: &'_ crate::source_state::trait_definition::Conformance,
    ) -> Checked<()> {
        let typed = self.typed;
        let unserved = |what| crate::read::unavailable(context, what);
        let parameters = typed.conformance_type_parameters(declaration);
        if parameters.len() != declaration.type_parameters.len() {
            return Err(foreign(
                context,
                "implementation lost its parameter telescope",
            ));
        }
        let plain = parameters.iter().all(|parameter| {
            crate::read::type_parameters::can_check_implementation_parameter(typed, parameter)
        });
        if !plain {
            return Err(unserved(
                "static implementation family needs its general binder or region proof",
            ));
        }
        let application =
            AppliedTraitScope::from_conformance(typed, declaration).ok_or_else(|| {
                foreign(
                    context,
                    "implementation has no complete exact trait application",
                )
            })?;
        if crate::read::subjects::served_trait_header(typed, application.declaration).is_err()
            || !typed
                .trait_type_parameters(application.declaration)
                .iter()
                .all(|parameter| {
                    crate::read::type_parameters::can_check_implementation_parameter(
                        typed, parameter,
                    ) || matches!(
                        parameter.kind,
                        crate::source_state::data::TypeParameterKind::Proposition { .. }
                    ) || record_binder(typed, application.declaration.symbol, parameter)
                })
        {
            return Err(unserved(
                "static implementation family needs its general binder or region proof",
            ));
        }
        // The header's trait arguments are open under this implementation's
        // own binders: a type such as `Padded<Count>` with its computed
        // length `Count + Bias`, or a static value such as `Value` in
        // `Selected<const Value: u64> satisfies Reading<Value>`. Form each as
        // the trait's formal at its position asks, here, where those binders
        // are declared; each closed use forms its own application.
        let formals = typed.trait_type_parameters(application.declaration);
        let arguments = typed
            .type_reference_table
            .type_reference_handles(declaration.arguments);
        if formals.len() != arguments.len() {
            return Err(foreign(
                context,
                "implementation header supplies another number of trait arguments",
            ));
        }
        let outer_lifetime_owner = std::mem::replace(&mut self.lifetime_owner, declaration.symbol);
        let formed = formals
            .iter()
            .zip(arguments)
            .try_for_each(|(formal, argument)| match &formal.kind {
                crate::source_state::data::TypeParameterKind::Type => {
                    self.template_type(context, declaration.symbol, parameters, *argument, 0)
                }
                _ if record_binder(typed, application.declaration.symbol, formal) => self
                    .generic_record_argument(context, declaration, &application, formal, *argument),
                crate::source_state::data::TypeParameterKind::Proposition { contract } => self
                    .generic_proposition_argument(
                        context,
                        declaration,
                        &application,
                        contract,
                        *argument,
                    ),
                kind => self.template_static_argument(
                    context,
                    declaration.symbol,
                    parameters,
                    kind,
                    *argument,
                ),
            });
        self.lifetime_owner = outer_lifetime_owner;
        formed?;
        for member in implementation_members(typed, context, declaration, application)? {
            let row = member.row;
            let implemented = member.receiver.declaration;
            if crate::read::subjects::served_trait_header(typed, implemented).is_err() {
                return Err(unserved(
                    "generic implementation needs its exact declaring trait header",
                ));
            }
            if row.source == crate::source_state::trait_definition::ConformanceRowSource::Reference
            {
                if !parameters.is_empty() || !implemented.type_parameters.is_empty() {
                    return Err(unserved("generic reference-row refinement"));
                }
                let realization = self.required_machine(
                    context,
                    row.realization_machine,
                    "selected implementation",
                )?;
                // A row may select an established conformer's entry only for
                // the requirement it already implements.
                if let Some((owner, supplied)) = self.conformer_requirement(context, realization)?
                    && (owner != row.declaring_trait
                        || !self.applies_requirement(supplied.symbol, row.requirement))
                {
                    return Err(crate::reject(
                        context,
                        declaration_origin(typed, declaration.symbol),
                        "selection row cannot rebind a declared conformer",
                    ));
                }
            }
            if !self.contains_generic_template(row.realization_machine)
                && typed
                    .machine_by_symbol(row.realization_machine)
                    .is_some_and(|machine| self.is_generic_template(machine))
            {
                self.record_generic_template(row.realization_machine);
            }
            let witness = crate::ConformanceWitness {
                declaring_trait: row.declaring_trait,
                requirement: row.requirement,
                implementation: row.realization_machine,
                value_arguments: Vec::new(),
            };
            self.record_conformance_witness(witness);
        }
        Ok(())
    }

    /// Check the relation's entire argument list under the implementation's binders.
    /// Every formal must match the carrier the applied trait names at that position.
    fn generic_proposition_argument(
        &mut self,
        context: MachineId,
        declaration: &Conformance,
        application: &AppliedTraitScope<'_>,
        contract: &crate::source_state::data::PropositionParameterSignature,
        argument: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<()> {
        use crate::source_state::data::TypeParameterKind;
        use crate::source_state::mathematical::MathematicalType;
        use crate::source_state::type_identity::TypeIdentityRequest;
        use crate::source_state::types::TypeReferenceNode;
        let typed = self.typed;
        let mismatch = || {
            crate::reject(
                context,
                declaration_origin(typed, declaration.symbol),
                "implementation's proposition argument must match its declared carrier and binders",
            )
        };
        let (symbol, arguments) = match typed.type_reference_table.type_reference(argument) {
            TypeReferenceNode::Generic {
                base_symbol,
                arguments,
                lifetime_arguments,
                ..
            } if lifetime_arguments.is_empty() => (
                *base_symbol,
                typed
                    .type_reference_table
                    .type_reference_handles(*arguments),
            ),
            TypeReferenceNode::Named { symbol, .. } => (*symbol, &[][..]),
            _ => return Err(mismatch()),
        };
        let (_, relation) = self.mathematical_definition(symbol).ok_or_else(mismatch)?;
        let parameters = typed.data_type_parameters.span_or_empty(relation.binders);
        let expected = typed.state_parameters.span_or_empty(contract.parameters);
        let supplied = typed.mathematical_parameters(relation.parameters);
        if parameters.len() != arguments.len()
            || expected.len() != supplied.len()
            || self.predicate_result(relation) != Some(symbols::FixedCoreDeclaration::Type)
        {
            return Err(mismatch());
        }
        let mut substitutions = Vec::with_capacity(arguments.len());
        for (parameter, &actual) in parameters.iter().zip(arguments) {
            if parameter.kind != TypeParameterKind::Type {
                return Err(crate::read::unavailable(
                    context,
                    "implementation's proposition argument uses an unsupported binder kind",
                ));
            }
            self.template_type(
                context,
                declaration.symbol,
                typed.conformance_type_parameters(declaration),
                actual,
                0,
            )?;
            crate::source_state::static_operand_binding::type_argument_meets_bounds(
                typed, parameter, actual,
            )
            .map_err(|_| mismatch())?;
            substitutions.push((parameter.symbol, actual));
        }
        for (expected, supplied) in expected.iter().zip(supplied) {
            let MathematicalType::Ordinary(reference) = typed.mathematical_type(supplied.ty) else {
                return Err(mismatch());
            };
            let required_type = application.type_identity(typed, expected.type_reference);
            if !required_type.is_valid() {
                return Err(foreign(
                    context,
                    "proposition parameter lost its required carrier identity",
                ));
            }
            if expected.relevance != supplied.relevance
                || required_type
                    != typed.type_identity_with_simultaneous_substitutions(TypeIdentityRequest {
                        substitutions: &substitutions,
                        ..TypeIdentityRequest::ordinary(*reference)
                    })
            {
                return Err(mismatch());
            }
        }
        Ok(())
    }

    /// A record argument of an implementation family's header, such as
    /// `StandardWriteFirst<'value>` for `Representation`'s `Encode`, read
    /// under the family's own lifetimes. Lifetimes are erased regions, so
    /// one check holds at every application: the argument conforms to its
    /// binder's bound, or to the base that bound refines, at the bound's
    /// application, and a closed argument's own conformance is checked.
    fn generic_record_argument(
        &mut self,
        context: MachineId,
        declaration: &crate::source_state::trait_definition::Conformance,
        application: &AppliedTraitScope<'program>,
        formal: &crate::source_state::data::TypeParameter,
        argument: crate::source_state::types::TypeReferenceHandle,
    ) -> Checked<()> {
        let typed = self.typed;
        let defect = |what| foreign(context, what);
        let selected_symbol = match typed.type_reference_table.type_reference(argument) {
            crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => *symbol,
            crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } => {
                *base_symbol
            }
            _ => {
                return Err(defect(
                    "implementation family argument is not a named record",
                ));
            }
        };
        let selected = typed
            .conformance_by_symbol(selected_symbol)
            .ok_or_else(|| defect("implementation family argument is not a named record"))?;
        let bound = application
            .bound_scope(typed, formal.symbol)
            .ok_or_else(|| defect("implementation binder has no unique exact bound"))?;
        let actual =
            AppliedTraitScope::from_conformance_type_reference(typed, argument, declaration.symbol)
                .ok_or_else(|| {
                    defect("implementation family argument has no complete application")
                })?;
        let mut expected = bound.clone();
        let fits = loop {
            if let Some(supplied) = actual.declaring_scope(typed, expected.declaration.symbol) {
                break supplied.same_application(typed, &expected);
            }
            let Some(base) = expected
                .declaration
                .refines
                .as_ref()
                .and_then(|base| expected.refined_base_scope(typed, base))
            else {
                break false;
            };
            expected = base;
        };
        if !fits {
            return Err(crate::reject(
                context,
                crate::SourceOrigin::of(
                    typed
                        .symbols
                        .symbol_provenance_source_span(declaration.symbol)
                        .unwrap_or_default(),
                ),
                format!(
                    "`{}` does not implement what `{}` requires",
                    typed.symbols.name(selected.symbol),
                    typed.symbols.name(formal.symbol),
                ),
            ));
        }
        // A family argument is itself checked: a closed one here, a
        // lifetime family as a subject of its own.
        if selected.lifetime_parameters.is_empty()
            && selected.trait_lifetime_arguments.is_empty()
            && typed.conformance_type_parameters(selected).is_empty()
        {
            if !self.conformance_declaration(context, selected.symbol)? {
                return Err(defect(
                    "implementation argument lost its implementation declaration",
                ));
            }
        } else {
            require_prepared_implementation_argument(typed, context, selected, true)?;
        }
        self.selected_record_bound(context, selected, &bound)
    }

    /// The selected record was checked against its own trait. Its receiver can
    /// require stronger contracts, even when no member is called.
    pub(in crate::read) fn selected_record_bound(
        &mut self,
        context: MachineId,
        selected: &'program Conformance,
        bound: &AppliedTraitScope<'program>,
    ) -> Checked<()> {
        let typed = self.typed;
        if bound.declaration.refines.is_none() {
            return Ok(());
        }
        bound
            .try_visit(typed, &mut |scope| {
                for original in typed.trait_machine_signatures(scope.declaration) {
                    if !scope.refines_requirement(typed, original) {
                        continue;
                    }
                    let requirement = typed
                        .refined_witness(scope, original.symbol)
                        .ok_or("refined selection has no prepared member contract")?;
                    let row = selected
                        .rows
                        .iter()
                        .find(|row| row.requirement == original.symbol)
                        .ok_or("refined selection lost its implementing member")?;
                    let witness = crate::ConformanceWitness {
                        declaring_trait: scope.declaration.symbol,
                        requirement,
                        implementation: row.realization_machine,
                        value_arguments: Vec::new(),
                    };
                    self.record_conformance_witness(witness);
                }
                Ok(())
            })
            .map_err(|reason| foreign(context, reason))
    }

    pub(in crate::read) fn conformance_declaration(
        &mut self,
        context: MachineId,
        symbol: SymbolHandle,
    ) -> Checked<bool> {
        self.applied_conformance_declaration(context, symbol, None)
    }

    pub(in crate::read) fn applied_conformance_declaration(
        &mut self,
        context: MachineId,
        symbol: SymbolHandle,
        selected: Option<(
            &'program crate::source_state::ClosedConformanceApplication,
            &str,
        )>,
    ) -> Checked<bool> {
        let typed = self.typed;
        let Some(declaration) = typed.conformance_by_symbol(symbol) else {
            return Ok(false);
        };
        self.admitted_declarations.include(symbol);
        let selected_identity = selected.map(|(_, identity)| identity);
        let position = match self
            .static_contracts
            .conformance_position(symbol, selected_identity)
        {
            Ok(_) => return Ok(true),
            Err(position) => position,
        };
        if (!declaration.type_parameters.is_empty() && selected.is_none())
            || !declaration.lifetime_parameters.is_empty()
            || !declaration.trait_lifetime_arguments.is_empty()
        {
            return Err(crate::read::unavailable(
                context,
                "static implementation family needs its general binder or region proof",
            ));
        }
        let schema = typed
            .trait_definition_by_symbol(declaration.trait_symbol)
            .ok_or_else(|| foreign(context, "implementation has no exact schema declaration"))?;
        if typed.core_vocabulary(schema.symbol)
            == Some(language_core::core_vocabulary::CoreVocabulary::AccessCustody)
        {
            return Err(crate::read::unavailable(
                context,
                "AccessCustody conformance agreement is not checked yet",
            ));
        }
        if typed.core_vocabulary(schema.symbol)
            == Some(language_core::core_vocabulary::CoreVocabulary::PrivateCallbackSlot)
        {
            // The slot has no callable rows. Its contract is the closed
            // relation between the semantic type, layout policy and callback.
            // A declaration must satisfy it even when no policy uses the slot.
            let selected = crate::source_state::expression::StaticMachineArgument {
                symbol,
                ..Default::default()
            };
            let sources = self
                .exact_toolchain_sources()
                .map_err(|reason| foreign(context, reason))?;
            typed
                .check_private_callback_slot_declaration(&selected, symbol, sources)
                .map_err(|reason| {
                    crate::reject(
                        context,
                        declaration_origin(typed, declaration.symbol),
                        reason,
                    )
                })?;
            if !schema.machines.is_empty()
                || !schema.requires.is_empty()
                || schema.refines.is_some()
                || !schema.refinement_clauses.is_empty()
            {
                return Err(foreign(
                    context,
                    "private callback slot has additional requirements",
                ));
            }
            let start = self.static_contracts.conformances.len();
            self.static_contracts.formed.insert(
                position,
                crate::callables::static_contracts::FormedConformance {
                    declaration: symbol,
                    application: selected_identity.map(str::to_owned),
                    questions: start..start,
                },
            );
            return Ok(true);
        }
        let has_proposition_parameter =
            typed.trait_type_parameters(schema).iter().any(|parameter| {
                matches!(
                    parameter.kind,
                    crate::source_state::data::TypeParameterKind::Proposition { .. }
                )
            });
        if !schema.is_boundary && has_proposition_parameter {
            schema_shape(typed, context, schema)?;
        } else {
            self.read_trait_schema(context, schema)?;
        }
        let application = match selected {
            Some((record, _)) => record.trait_scope.scope(typed),
            None => AppliedTraitScope::from_conformance(typed, declaration),
        }
        .ok_or_else(|| {
            foreign(
                context,
                "implementation has no complete exact trait application",
            )
        })?;
        for parameter in typed.trait_type_parameters(schema) {
            let bound_trait_symbol = match parameter.kind {
                crate::source_state::data::TypeParameterKind::Implementation => {
                    let mut bounds = schema
                        .conformance_bounds
                        .iter()
                        .filter(|bound| bound.binder == parameter.symbol);
                    let (Some(bound), None) = (bounds.next(), bounds.next()) else {
                        return Err(foreign(
                            context,
                            "implementation binder has no unique exact bound",
                        ));
                    };
                    bound.trait_symbol
                }
                crate::source_state::data::TypeParameterKind::Const { type_reference } => {
                    let Some(bound_schema) =
                        typed.static_record_schema(type_reference, schema.symbol)
                    else {
                        continue;
                    };
                    bound_schema.declaration.symbol
                }
                _ => continue,
            };
            let argument = application.parameter_argument(typed, parameter.symbol);
            if !typed.type_reference_table.contains_type_reference(argument) {
                return Err(foreign(
                    context,
                    "implementation argument is not closed in its source scope",
                ));
            }
            let (selected_impl, is_generic) = match typed
                .type_reference_table
                .type_reference(argument)
            {
                crate::source_state::types::TypeReferenceNode::Named { symbol, .. } => {
                    let Some(selected_impl) = typed.conformance_by_symbol(*symbol) else {
                        return Err(foreign(
                            context,
                            "implementation argument does not name an exact operation record",
                        ));
                    };
                    (selected_impl, false)
                }
                crate::source_state::types::TypeReferenceNode::Generic { base_symbol, .. } => {
                    let Some(selected_impl) = typed.conformance_by_symbol(*base_symbol) else {
                        return Err(foreign(
                            context,
                            "implementation argument does not name an exact operation record",
                        ));
                    };
                    (selected_impl, true)
                }
                crate::source_state::types::TypeReferenceNode::ConstExpression(_) => {
                    return Err(crate::read::unavailable(
                        context,
                        "applied implementation argument needs closed source preparation",
                    ));
                }
                _ => {
                    return Err(foreign(
                        context,
                        "implementation argument does not name an exact operation record",
                    ));
                }
            };
            let conforms = AppliedTraitScope::conforms_through_refinement(
                typed,
                selected_impl,
                bound_trait_symbol,
            );
            if conforms
                && !is_generic
                && !application.implementation_fits_bound(typed, parameter.symbol, selected_impl)
            {
                return Err(crate::reject(
                    context,
                    crate::SourceOrigin::of(
                        typed
                            .symbols
                            .symbol_provenance_source_span(declaration.symbol)
                            .unwrap_or_default(),
                    ),
                    format!(
                        "`{}` implements `{}` at another application than its binder requires",
                        typed.symbols.name(selected_impl.symbol),
                        typed.symbols.name(bound_trait_symbol),
                    ),
                ));
            }
            if !conforms {
                let impl_name = typed.symbols.name(selected_impl.symbol);
                let actual_trait = typed.symbols.name(selected_impl.trait_symbol);
                let expected_trait = typed.symbols.name(bound_trait_symbol);
                return Err(crate::reject(
                    context,
                    crate::SourceOrigin::of(
                        typed
                            .symbols
                            .symbol_provenance_source_span(declaration.symbol)
                            .unwrap_or_default(),
                    ),
                    format!(
                        "`{impl_name}` implements `{actual_trait}<>`, which neither is nor inherits `{expected_trait}`"
                    ),
                ));
            }
            let selected_capture = if is_generic {
                application
                    .named_implementation_argument(typed, parameter.symbol)
                    .map_err(|reason| foreign(context, reason))?
                    .capture
            } else {
                None
            };
            let formed = if let Some(capture) = selected_capture {
                let record = &typed
                    .captured_machine_applications
                    .get(capture)
                    .conformance_application;
                let identity =
                    std::str::from_utf8(record.identity_encoding.as_ref()).map_err(|_| {
                        foreign(
                            context,
                            "implementation argument capture has non-UTF-8 application identity",
                        )
                    })?;
                self.applied_conformance_declaration(
                    context,
                    selected_impl.symbol,
                    Some((record, identity)),
                )?
            } else {
                // A record with no binders of its own is closed even when it
                // applies its trait (`Write satisfies TryFrom<Pair, Frame,
                // Failure>`): its declaration is its only instance.
                require_prepared_implementation_argument(typed, context, selected_impl, false)?;
                self.conformance_declaration(context, selected_impl.symbol)?
            };
            let bound = application
                .bound_scope(typed, parameter.symbol)
                .ok_or_else(|| foreign(context, "implementation binder lost its exact bound"))?;
            self.selected_record_bound(context, selected_impl, &bound)?;
            if !formed {
                return Err(foreign(
                    context,
                    "implementation argument lost its implementation declaration",
                ));
            }
        }
        let capture = selected
            .map(|(record, _)| {
                let mut groups =
                    typed
                        .captured_machine_applications
                        .iter()
                        .filter(|(_, capture)| {
                            capture.binding_application() == record.callable_application
                                && capture.conformance_application == *record
                        });
                match (groups.next(), groups.next()) {
                    (Some((_, group)), None) => Ok(group),
                    _ => Err(foreign(
                        context,
                        "selected provider has no unique set of prepared member bodies",
                    )),
                }
            })
            .transpose()?;
        // Check each generic body against the public contract even when no
        // call in this compilation needs a concrete implementation.
        if schema.is_boundary && self.is_generic_conformance(declaration) {
            self.generic_conformance_witnesses(context, declaration)?;
        }
        let conformance_root = application.clone();
        let conformance_boundary_slots = if schema.is_boundary {
            crate::source_state::service_declarations::projection::inherited_scopes(
                typed,
                conformance_root.clone(),
            )
            .map_err(|diagnostic| inherited_scopes_refusal(context, diagnostic))?
            .into_iter()
            .filter(|scope| scope.declaration.is_boundary)
            .collect::<Vec<_>>()
        } else {
            Vec::new()
        };
        let mut questions = Vec::with_capacity(declaration.rows.len());
        for member in implementation_members(typed, context, declaration, application)? {
            let application = &member.receiver;
            let required = member.requirement;
            let row = member.row;
            let application_identity = application
                .portable_application_identity(typed)
                .and_then(|identity| typed.type_identity_text(identity))
                .filter(|identity| !identity.is_empty())
                .ok_or_else(|| {
                    foreign(
                        context,
                        "implementation requirement has no portable receiver identity",
                    )
                })?;
            let supplied =
                self.required_machine(context, row.realization_machine, "selected implementation")?;
            if row.source == crate::source_state::trait_definition::ConformanceRowSource::Reference
                && let Some((owner, required)) = self.conformer_requirement(context, supplied)?
            {
                let same_requirement = owner == row.declaring_trait
                    && self.applies_requirement(required.symbol, row.requirement);
                let own_scope =
                    if same_requirement && !application.declaration.type_parameters.is_empty() {
                        typed
                            .machine_conformance_requirement_scope(
                                supplied.symbol,
                                owner,
                                row.requirement,
                            )
                            .map_err(|reason| foreign(context, reason))?
                    } else {
                        None
                    };
                let compatible_application = same_requirement
                    && (application.declaration.type_parameters.is_empty()
                        || own_scope.as_ref().is_some_and(|own| {
                            if own.same_application(typed, application) {
                                true
                            } else if let Some(diffs) =
                                application.same_family_index_differences(typed, own)
                            {
                                let expected_scope =
                                    std::sync::Arc::new(crate::source_state::SourceTypeScope {
                                        parent: Some(self.source_scope.clone()),
                                        substitutions: application.substitutions.clone(),
                                        rigid_parameters: Vec::new(),
                                    });
                                let actual_scope =
                                    std::sync::Arc::new(crate::source_state::SourceTypeScope {
                                        parent: Some(self.source_scope.clone()),
                                        substitutions: own.substitutions.clone(),
                                        rigid_parameters: Vec::new(),
                                    });
                                self.admit_same_family_trait_differences(
                                    context,
                                    &diffs,
                                    &expected_scope,
                                    &actual_scope,
                                    crate::SourceOrigin::of(
                                        typed
                                            .symbols
                                            .symbol_source_span(declaration.symbol)
                                            .unwrap_or_default(),
                                    ),
                                )
                            } else {
                                false
                            }
                        }));
                if !compatible_application {
                    return Err(crate::reject(
                        context,
                        declaration_origin(typed, declaration.symbol),
                        "selection row cannot rebind a declared conformer",
                    ));
                }
            }
            let Some([state]) = typed.machine_states(supplied).as_array() else {
                return Err(foreign(
                    context,
                    "implementation row has no unique selected entry",
                ));
            };
            if state.symbol != row.realization_state {
                return Err(foreign(
                    context,
                    "implementation row changes the selected entry state",
                ));
            }
            if row.source.owns_realization() {
                let (owner, owned) = typed
                    .owned_conformance_realization(supplied.symbol)
                    .ok_or_else(|| {
                        foreign(
                            context,
                            "implementation body lost its exact owning conformance row",
                        )
                    })?;
                if owner.symbol != declaration.symbol || owned != row {
                    return Err(foreign(
                        context,
                        "implementation body changes its exact owning conformance row",
                    ));
                }
            }
            let original = supplied;
            let supplied = if let Some(capture) = capture.filter(|_| row.source.owns_realization())
            {
                capture
                    .declaration(original.symbol)
                    .map_err(|reason| foreign(context, reason))?
                    .filter(|body| {
                        typed
                            .captured_conformance_owner(capture, body)
                            .is_some_and(|owner| owner.symbol == symbol)
                    })
                    .and_then(|body| typed.machine_by_symbol(body.instance))
                    .ok_or_else(|| {
                        foreign(context, "selected provider lost its checked member body")
                    })?
            } else {
                supplied
            };
            let members =
                self.conformance_method_bodies(context, application, required, supplied)?;
            for (applied_requirement, supplied) in members {
                let implementation = if self.select_native_provider(context, supplied.symbol)? {
                    SourceImplementation::Native(supplied.symbol)
                } else {
                    let machine = self.subject_machine(supplied.symbol)?;
                    self.fixed_contracts
                        .push(crate::read::FixedContract::Interface(machine));
                    SourceImplementation::Machine(machine)
                };
                let is_boundary_member = application.declaration.is_boundary || schema.is_boundary;
                let scope = self.applied_scope(context, application)?;
                // The requirement's clauses name this implementation's rows.
                let outer = self.witness_conformance.replace(symbol);
                let signature = self.static_requirement_signature(
                    context,
                    applied_requirement,
                    scope,
                    is_boundary_member,
                    false,
                );
                self.witness_conformance = outer;
                let signature = signature?;
                if signature
                    .parameters
                    .iter()
                    .any(|value| matches!(value, ValueType::Rigid(_)))
                    || matches!(signature.result, Some(ValueType::Rigid(_)))
                {
                    return Err(foreign(
                        context,
                        "conformance requirement retains an unapplied abstract carrier",
                    ));
                }
                let envelope =
                    self.static_envelope(context, applied_requirement, is_boundary_member)?;
                if is_boundary_member && matches!(implementation, SourceImplementation::Machine(_))
                {
                    let requirement = if typed
                        .closed_requirement_application(applied_requirement.symbol)
                        .is_some()
                        || application.keeps_declared_signatures(typed)
                    {
                        applied_requirement.symbol
                    } else {
                        let mut closed = typed.closed_requirement_applications().filter(|closed| {
                            closed.template == applied_requirement.symbol
                                && typed.requirement_application_matches_contract_scope(
                                    closed.signature.symbol,
                                    application,
                                )
                                && closed.local_arguments.is_empty()
                        });
                        let selected = closed.next().ok_or_else(|| {
                            foreign(
                                context,
                                "boundary implementation lost its prepared exact receiving application",
                            )
                        })?;
                        if closed.next().is_some() {
                            return Err(foreign(
                                context,
                                "boundary implementation has ambiguous receiving applications",
                            ));
                        }
                        selected.signature.symbol
                    };
                    let mut templates = typed
                        .machine_specializations
                        .iter()
                        .filter(|receipt| receipt.instance == supplied.symbol);
                    let template = templates
                        .next()
                        .map_or(original.symbol, |receipt| receipt.template);
                    if templates.next().is_some() {
                        return Err(foreign(
                            context,
                            "provider body has ambiguous specialization provenance",
                        ));
                    }
                    let original = self.required_machine(context, template, "provider template")?;
                    let provider_identity = match selected_identity {
                        Some(identity) => identity.to_owned(),
                        None => typed
                            .normalized_hermetic_symbol_identity(
                                typed.implementation_value_head(symbol),
                            )
                            .map_err(|reason| foreign(context, reason))?,
                    };
                    let source_requirement = typed.trait_requirement_callable_identity_text(
                        application.declaration,
                        required,
                    );
                    let source_candidate = typed
                        .machine_callable_identity_text(original)
                        .ok_or_else(|| {
                            foreign(context, "provider body has no original callable identity")
                        })?;
                    let package = typed.symbols.symbol_package_identity(template);
                    let target_slots: Vec<Option<SymbolHandle>> =
                        if application.declaration.is_boundary {
                            vec![None]
                        } else {
                            conformance_boundary_slots
                                .iter()
                                .filter(|slot| {
                                    slot.declaring_scope(typed, application.declaration.symbol)
                                        .is_some_and(|inherited| {
                                            inherited.same_application(typed, application)
                                        })
                                })
                                .map(|slot| Some(slot.declaration.symbol))
                                .collect()
                        };
                    if target_slots.is_empty() {
                        return Err(foreign(
                            context,
                            "boundary implementation lost its owning boundary slot",
                        ));
                    }
                    for slot in target_slots {
                        let (boundary, _) = self
                            .read_slot_boundary_declaration(context, slot, requirement)?
                            .ok_or_else(|| {
                                foreign(
                                    context,
                                    "boundary implementation lost its genuine required header",
                                )
                            })?;
                        questions.push(SourceConformance {
                            declaration: symbol,
                            requirement: applied_requirement.symbol,
                            application: application_identity.clone(),
                            implementation,
                            captured_scalars: Vec::new(),
                            signature: signature.clone(),
                            envelope: envelope.clone(),
                            provider: Some(StaticProviderCandidate {
                                boundary,
                                declaration: symbol,
                                provider_identity: provider_identity.clone(),
                                source_requirement: source_requirement.clone(),
                                source_candidate: source_candidate.clone(),
                                package,
                            }),
                        });
                    }
                } else {
                    questions.push(SourceConformance {
                        declaration: symbol,
                        requirement: applied_requirement.symbol,
                        application: application_identity.clone(),
                        implementation,
                        captured_scalars: Vec::new(),
                        signature,
                        envelope,
                        provider: None,
                    });
                }
            }
        }
        let start = self.static_contracts.conformances.len();
        self.static_contracts.conformances.extend(questions);
        self.static_contracts.formed.insert(
            position,
            crate::callables::static_contracts::FormedConformance {
                declaration: symbol,
                application: selected_identity.map(str::to_owned),
                questions: start..self.static_contracts.conformances.len(),
            },
        );
        Ok(true)
    }

    pub(in crate::read) fn applied_scope(
        &mut self,
        context: MachineId,
        application: &AppliedTraitScope<'_>,
    ) -> Checked<RequirementTypeScope> {
        let typed = self.typed;
        let outer = std::mem::take(&mut self.scope);
        // A non-generic conformance supplies its receiver arguments together,
        // independently of which parameters its chosen method uses.
        let read = (|| -> Checked<_> {
            let mut substitutions = Vec::new();
            let mut values = Vec::new();
            for binder in typed.trait_type_parameters(application.declaration) {
                match binder.kind {
                    crate::source_state::data::TypeParameterKind::Type => {
                        let actual = application.parameter_argument(typed, binder.symbol);
                        substitutions.push((binder.symbol, actual));
                        let value = self.value_type(context, actual)?;
                        values.push((binder.symbol, value));
                    }
                    crate::source_state::data::TypeParameterKind::Proposition { .. }
                    | crate::source_state::data::TypeParameterKind::Machine { .. } => {
                        let actual = application.parameter_argument(typed, binder.symbol);
                        substitutions.push((binder.symbol, actual));
                    }
                    _ => {}
                }
            }
            Ok((values, substitutions))
        })();
        self.scope = outer;
        let (values, substitutions) = read?;
        Ok(RequirementTypeScope {
            values,
            source: self.extended_source_scope(substitutions),
        })
    }
}

fn require_prepared_implementation_argument(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    selected: &Conformance,
    allow_lifetime_family: bool,
) -> Checked<()> {
    let unprepared_lifetimes = !allow_lifetime_family
        && (!selected.trait_lifetime_arguments.is_empty()
            || !selected.lifetime_parameters.is_empty());
    if unprepared_lifetimes || !typed.conformance_type_parameters(selected).is_empty() {
        return Err(crate::read::unavailable(
            context,
            "generic implementation argument needs closed source preparation",
        ));
    }
    Ok(())
}

fn schema_shape(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    schema: &TraitDefinition,
) -> Checked<()> {
    schema_local_shape(typed, context, schema)
}

fn schema_local_shape(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    schema: &TraitDefinition,
) -> Checked<()> {
    if !typed.symbols.symbols().nodes().is_valid(schema.symbol) {
        return Err(foreign(
            context,
            format!(
                "trait `{}` has a stale declaration symbol",
                schema.name.as_str()
            ),
        ));
    }
    // `served_trait_header` already refuses boundary lifetime parameters and
    // non-default parameter property bounds (`DataProperties::default()`).
    crate::read::subjects::served_trait_header(typed, schema)
        .map_err(|reason| crate::read::unavailable(context, reason))?;
    let parameters = typed
        .data_type_parameters
        .span(schema.type_parameters)
        .ok_or_else(|| foreign(context, "trait type telescope is stale"))?;
    let mut seen = Vec::with_capacity(parameters.len());
    for parameter in parameters {
        if !typed.symbols.symbols().nodes().is_valid(parameter.symbol)
            || seen.contains(&parameter.symbol)
            || typed.symbols.get(parameter.symbol).parent != schema.symbol
        {
            return Err(foreign(
                context,
                "trait type telescope has a stale, duplicate, or foreign binder",
            ));
        }
        seen.push(parameter.symbol);
    }
    Ok(())
}

#[derive(Default)]
struct VisitedHandleSet {
    entries: Vec<(u32, u32)>,
    slots: Option<Box<[Option<usize>]>>,
}

impl VisitedHandleSet {
    fn contains_pair(&self, handle_key: (u32, u32)) -> bool {
        let Some(slots) = self.slots.as_deref() else {
            return self.entries.contains(&handle_key);
        };
        let slot_mask = slots.len() - 1;
        let mut slot_position = (symbol_pair_hash(handle_key) as usize) & slot_mask;
        while let Some(entry_index) = slots[slot_position] {
            if self.entries[entry_index] == handle_key {
                return true;
            }
            slot_position = (slot_position + 1) & slot_mask;
        }
        false
    }

    fn rebuild_slots(&mut self, slot_count: usize) {
        let mut slots = vec![None; slot_count].into_boxed_slice();
        let slot_mask = slot_count - 1;
        for (entry_index, handle_key) in self.entries.iter().copied().enumerate() {
            let mut slot_position = (symbol_pair_hash(handle_key) as usize) & slot_mask;
            while slots[slot_position].is_some() {
                slot_position = (slot_position + 1) & slot_mask;
            }
            slots[slot_position] = Some(entry_index);
        }
        self.slots = Some(slots);
    }

    fn insert<Node>(&mut self, handle: arena::Handle<Node>) -> bool {
        let handle_key = (handle.arena_index(), handle.generation());
        if self.contains_pair(handle_key) {
            return false;
        }
        let entry_index = self.entries.len();
        self.entries.push(handle_key);
        if let Some(slots) = self.slots.as_deref_mut() {
            if self.entries.len() * 2 >= slots.len() {
                let next_slot_count = (slots.len() * 2).max(32);
                self.rebuild_slots(next_slot_count);
            } else {
                let slot_mask = slots.len() - 1;
                let mut slot_position = (symbol_pair_hash(handle_key) as usize) & slot_mask;
                while slots[slot_position].is_some() {
                    slot_position = (slot_position + 1) & slot_mask;
                }
                slots[slot_position] = Some(entry_index);
            }
        } else if self.entries.len() > REQUIREMENT_TABLE_INLINE_LIMIT {
            self.rebuild_slots(64);
        }
        true
    }
}

struct SignatureReferences<'a> {
    typed: &'a crate::source_state::TypedTrees,
    binders: Vec<SymbolHandle>,
    types: VisitedHandleSet,
    expressions: VisitedHandleSet,
    contracts: VisitedHandleSet,
    error: Option<&'static str>,
}
impl Extend<SymbolHandle> for SignatureReferences<'_> {
    fn extend<I: IntoIterator<Item = SymbolHandle>>(&mut self, symbols: I) {
        if symbols
            .into_iter()
            .any(|symbol| !self.typed.symbols.symbols().nodes().is_valid(symbol))
        {
            self.error = Some("static signature references a stale declaration");
        }
    }
}
impl crate::source_state::references::TypedReferences for SignatureReferences<'_> {
    fn derived_declaration_references(&self) -> bool {
        false
    }
    fn type_reference(
        &mut self,
        reference: crate::source_state::types::TypeReferenceHandle,
    ) -> bool {
        if !self
            .typed
            .type_reference_table
            .contains_type_reference(reference)
        {
            self.error = Some("static signature has a stale type reference");
            return false;
        }
        if let crate::source_state::types::TypeReferenceNode::Named { symbol, .. } =
            self.typed.type_reference_table.type_reference(reference)
            && self.typed.symbols.symbols().nodes().is_valid(*symbol)
            && self.typed.symbols.get(*symbol).kind == symbols::SymbolKind::TypeParameter
            && !self.binders.contains(symbol)
        {
            self.error = Some("static signature has an out-of-scope type binder");
            return false;
        }
        self.types.insert(reference)
    }
    fn expression(
        &mut self,
        expression: crate::source_state::expression::ExpressionHandle,
    ) -> bool {
        if !self.typed.expression_table.expression_is_valid(expression) {
            self.error = Some("static signature has a stale contract operand");
            return false;
        }
        self.expressions.insert(expression)
    }
    fn callable_contract(
        &mut self,
        contract: crate::source_state::callable_values::RuntimeCallableContractHandle,
    ) -> bool {
        if !self.typed.runtime_callable_contracts.is_valid(contract) {
            self.error = Some("static signature has a stale callable contract");
            return false;
        }
        self.contracts.insert(contract)
    }
}
fn validate_references(
    typed: &crate::source_state::TypedTrees,
    context: MachineId,
    signature: &StateSignature,
    binders: Vec<SymbolHandle>,
) -> Checked<()> {
    let mut references = SignatureReferences {
        typed,
        binders,
        types: VisitedHandleSet::default(),
        expressions: VisitedHandleSet::default(),
        contracts: VisitedHandleSet::default(),
        error: None,
    };
    crate::source_state::references::visit_signature(typed, &mut references, signature);
    references
        .error
        .map_or(Ok(()), |reason| Err(foreign(context, reason)))
}

/// A trait binder that holds a named record (`const Model:
/// RepresentationModel<Value, Frame>` or an implementation binder).
fn record_binder(
    typed: &crate::source_state::TypedTrees,
    trait_symbol: SymbolHandle,
    parameter: &crate::source_state::data::TypeParameter,
) -> bool {
    match parameter.kind {
        crate::source_state::data::TypeParameterKind::Implementation => true,
        crate::source_state::data::TypeParameterKind::Const { type_reference } => typed
            .static_record_schema(type_reference, trait_symbol)
            .is_some(),
        _ => false,
    }
}

#[cfg(test)]
mod parent_contract_tests {
    use super::*;
    use crate::source_inputs::SourceMap;
    use crate::source_state::trait_definition::TraitRequirement;
    use crate::source_symbols::SymbolTableBuilder;
    use source_admission::SourceOrigin;
    use source_text::{SourceSpan, Span};
    use std::sync::Arc;
    use symbols::{SymbolKind, SymbolNameRef};

    #[test]
    fn an_ordinary_parent_with_a_method_requires_a_contract_owner() {
        let mut sources = SourceMap::default();
        let source = sources
            .add_with_metadata(
                "parents/main.omg".into(),
                "Wire Marker".into(),
                "parents".into(),
                semantic_vocabulary::PackageKeyIdentity::from_digest([7; 32]),
                SourceOrigin::User,
            )
            .source_id;
        let mut symbols = SymbolTableBuilder::with_sources(Some(Arc::new(sources)));
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let declarations = symbols.insert_children(
            root,
            [
                (
                    SymbolKind::Trait,
                    SymbolNameRef::Source(SourceSpan::new(source, Span::new(0, 4))),
                ),
                (
                    SymbolKind::Trait,
                    SymbolNameRef::Source(SourceSpan::new(source, Span::new(5, 11))),
                ),
            ],
        );
        let boundary = declarations.handle_at(0);
        let ordinary = declarations.handle_at(1);
        let method = symbols
            .insert_children(
                ordinary,
                [(SymbolKind::State, SymbolNameRef::Static("read"))],
            )
            .handle_at(0);
        let mut typed = crate::source_state::TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let parents = typed.trait_requirements.insert_many([TraitRequirement {
            symbol: ordinary,
            name: crate::source_state::name::Identifier::generated("Marker"),
            lifetime_arguments: Vec::new(),
            arguments: Default::default(),
            source_span: SourceSpan::new(source, Span::new(5, 11)),
        }]);
        let unit = typed
            .type_reference_table
            .insert(crate::source_state::types::TypeReferenceNode::Unit);
        let machines = typed.trait_machine_signatures.insert_many([StateSignature {
            symbol: method,
            name: crate::source_state::name::Identifier::generated("read"),
            return_type: unit,
            ..Default::default()
        }]);
        typed.push_trait_definition(TraitDefinition {
            symbol: ordinary,
            name: crate::source_state::name::Identifier::generated("Marker"),
            machines,
            ..Default::default()
        });
        typed.push_trait_definition(TraitDefinition {
            symbol: boundary,
            name: crate::source_state::name::Identifier::generated("Wire"),
            is_boundary: true,
            requires: parents,
            ..Default::default()
        });
        let context = MachineId::new(1).unwrap();
        let mut open_program = Program::new(&typed, false);
        let refusal = open_program
            .selected_declarations(context, &[boundary])
            .expect_err(
                "an ordinary parent leaving reaches open must reject at the boundary trait",
            );
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert!(refusal.detail.contains("reaches"), "{}", refusal.detail);

        // Once the ordinary parent closes its reaches and crashes clauses,
        // the boundary slot admits it as a closed inherited contract.
        let no_services = typed.service_reach_rows.intern(Vec::new());
        typed.authored_service_reach_rows.push(
            crate::source_state::signature::AuthoredServiceReachRow {
                owner: method,
                keyword_source_spans: vec![SourceSpan::new(source, Span::new(5, 11))],
                targets: Vec::new(),
                installation_bound: false,
            },
        );
        {
            let mut signature = typed.trait_machine_signatures.get_mut(machines.start());
            signature.service_reach_row = no_services;
            signature.contract_axes = language_core::CallableContractAxes::CLOSED_NONE;
        }
        let mut program = Program::new(&typed, false);
        program.selected_declarations(context, &[boundary]).unwrap();
        assert_eq!(program.services.len(), 1);
        assert!(program.services.iter().all(|(_, (scope, parents))| {
            scope.declaration.symbol == boundary && parents.is_empty()
        }));
        assert_eq!(program.boundary_parent_contracts.len(), 1);
        let mut policies = crate::read::calling::SourceCallingPolicies::default();
        program
            .prepare_calling_policies(context, None, &mut policies)
            .unwrap();
        program
            .require_complete_boundary_parent_contracts(context, &policies)
            .unwrap();
    }

    #[test]
    fn ordinary_trait_as_boundary_schema_refuses_as_foreign_identity() {
        let typed = crate::source_state::TypedTrees::default();
        let mut program = Program::new(&typed, false);
        let ordinary = TraitDefinition {
            is_boundary: false,
            ..Default::default()
        };
        let refusal = program
            .boundary_trait_declaration(MachineId::new(1).unwrap(), &ordinary)
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert_eq!(refusal.detail, "boundary schema names an ordinary trait");
    }

    #[test]
    fn static_envelope_rejects_missing_boundary_ceiling_and_ordinary_installation_bound() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let owner = symbols
            .insert_children(
                root,
                [(SymbolKind::Trait, SymbolNameRef::Static("Service"))],
            )
            .handle_at(0);
        let method = symbols
            .insert_children(
                owner,
                [(SymbolKind::State, SymbolNameRef::Static("perform"))],
            )
            .handle_at(0);
        let mut typed = crate::source_state::TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = typed
            .type_reference_table
            .insert(crate::source_state::types::TypeReferenceNode::Unit);
        let empty_reach = typed.service_reach_rows.intern(Vec::new());
        let open_signature = StateSignature {
            symbol: method,
            name: crate::source_state::name::Identifier::generated("perform"),
            return_type: unit,
            service_reach_row: empty_reach,
            ..Default::default()
        };
        let context = MachineId::new(1).unwrap();

        // Positive: an ordinary requirement may omit its reach ceiling (open).
        let program = Program::new(&typed, false);
        let open_envelope = program
            .static_envelope(context, &open_signature, false)
            .expect("ordinary requirement may leave reach open");
        assert!(matches!(
            open_envelope.service_reach,
            SourceServiceCeiling::Open
        ));

        // Negative: a boundary requirement without an authored reach ceiling is a violation.
        let missing = program
            .static_envelope(context, &open_signature, true)
            .unwrap_err();
        assert_eq!(
            missing.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(
            missing.detail,
            "boundary requirement has no authored finite service ceiling"
        );

        // Author the reach ceiling and mark it installation-bound.
        typed.authored_service_reach_rows.push(
            crate::source_state::signature::AuthoredServiceReachRow {
                owner: method,
                keyword_source_spans: Vec::new(),
                targets: Vec::new(),
                installation_bound: true,
            },
        );
        let installation_bound = StateSignature {
            service_reach_is_installation_bound: true,
            ..open_signature
        };
        let program = Program::new(&typed, false);

        // Positive: a boundary requirement admits an authored installation-bound ceiling.
        let closed_envelope = program
            .static_envelope(context, &installation_bound, true)
            .expect("boundary requirement may carry an installation-bound ceiling");
        assert!(matches!(
            closed_envelope.service_reach,
            SourceServiceCeiling::Closed(_)
        ));

        // Negative: an ordinary requirement cannot carry an unresolved installation-bound ceiling.
        let ordinary_bound = program
            .static_envelope(context, &installation_bound, false)
            .unwrap_err();
        assert_eq!(
            ordinary_bound.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(
            ordinary_bound.detail,
            "static service ceiling is bound to an unresolved installation"
        );
    }

    #[test]
    fn schema_local_shape_classifies_stale_symbol_as_foreign_identity() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let valid_trait = symbols
            .insert_children(root, [(SymbolKind::Trait, SymbolNameRef::Static("Valid"))])
            .handle_at(0);
        let typed = crate::source_state::TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let context = MachineId::new(1).unwrap();

        // Positive: a valid trait declaration passes local shape checks.
        let valid = TraitDefinition {
            symbol: valid_trait,
            name: crate::source_state::name::Identifier::generated("Valid"),
            ..Default::default()
        };
        schema_local_shape(&typed, context, &valid).expect("valid trait symbol must pass");

        // Negative: a stale/invalid trait symbol is a ForeignIdentity defect.
        let stale = TraitDefinition {
            symbol: SymbolHandle::default(),
            name: crate::source_state::name::Identifier::generated("Stale"),
            ..Default::default()
        };
        let refusal = schema_local_shape(&typed, context, &stale).unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
        assert!(refusal.detail.contains("stale declaration symbol"));
    }

    #[test]
    fn inherited_scopes_refusal_separates_language_violations_from_foreign_defects() {
        let context = MachineId::new(1).unwrap();
        let cycle = inherited_scopes_refusal(
            context,
            diagnostics::Diagnostic::error(
                "cannot read service contract for `A`: applied trait traversal has an inherited declaration cycle",
            ),
        );
        assert_eq!(
            cycle.reason,
            terminal_check_tables::RefusalReason::Violation
        );

        let conflict = inherited_scopes_refusal(
            context,
            diagnostics::Diagnostic::error(
                "cannot read service contract for `A`: the receiver is inherited with different applications",
            ),
        );
        assert_eq!(
            conflict.reason,
            terminal_check_tables::RefusalReason::Violation
        );

        let missing_parent = inherited_scopes_refusal(
            context,
            diagnostics::Diagnostic::error(
                "cannot read service contract for `A`: applied trait parent has no exact declaration",
            ),
        );
        assert_eq!(
            missing_parent.reason,
            terminal_check_tables::RefusalReason::ForeignIdentity
        );
    }

    #[test]
    fn generic_proposition_argument_rejects_non_proposition_argument_as_violation() {
        let mut symbols = SymbolTableBuilder::default();
        let root = symbols.insert_root(SymbolKind::Root, SymbolNameRef::Static("root"));
        let decls = symbols.insert_children(
            root,
            [
                (SymbolKind::Trait, SymbolNameRef::Static("Checked")),
                (SymbolKind::Conformance, SymbolNameRef::Static("Impl")),
            ],
        );
        let trait_symbol = decls.handle_at(0);
        let conformance_symbol = decls.handle_at(1);
        let mut typed = crate::source_state::TypedTrees {
            symbols: symbols.finish(),
            ..Default::default()
        };
        let unit = typed
            .type_reference_table
            .insert(crate::source_state::types::TypeReferenceNode::Unit);
        typed.push_trait_definition(TraitDefinition {
            symbol: trait_symbol,
            name: crate::source_state::name::Identifier::generated("Checked"),
            ..Default::default()
        });
        let trait_def = typed.trait_definition_by_symbol(trait_symbol).unwrap();
        let scope = AppliedTraitScope::abstract_scope(trait_def);
        let declaration = Conformance {
            symbol: conformance_symbol,
            trait_symbol,
            ..Default::default()
        };
        let contract = crate::source_state::data::PropositionParameterSignature::default();
        let mut program = Program::new(&typed, false);
        let refusal = program
            .generic_proposition_argument(
                MachineId::new(1).unwrap(),
                &declaration,
                &scope,
                &contract,
                unit,
            )
            .unwrap_err();
        assert_eq!(
            refusal.reason,
            terminal_check_tables::RefusalReason::Violation
        );
        assert_eq!(
            refusal.detail,
            "implementation's proposition argument must match its declared carrier and binders"
        );
    }

    #[test]
    fn requirement_table_and_visited_handle_set_rehash_cleanly() {
        let mut requirements = RequirementTable::default();
        for step in 0u32..40 {
            let requirement_key = (step, (step % 3) + 1);
            assert!(requirements.insert_unique(requirement_key, step * 10));
            assert!(!requirements.insert_unique(requirement_key, step * 10 + 1));
        }
        assert_eq!(requirements.len(), 40);
        assert!(requirements.slots.is_some());
        for step in (0u32..40).rev() {
            let requirement_key = (step, (step % 3) + 1);
            assert_eq!(requirements.take(requirement_key), Some(step * 10));
            assert_eq!(requirements.take(requirement_key), None);
        }
        assert_eq!(requirements.take((99, 1)), None);

        let mut arena_nodes = arena::Arena::new();
        let handles: Vec<arena::Handle<u32>> =
            (0u32..36).map(|value| arena_nodes.insert(value)).collect();
        let mut visited = VisitedHandleSet::default();
        for &handle in &handles {
            assert!(visited.insert(handle));
            assert!(!visited.insert(handle));
        }
        assert!(visited.slots.is_some());
        for &handle in &handles {
            assert!(!visited.insert(handle));
        }
    }
}

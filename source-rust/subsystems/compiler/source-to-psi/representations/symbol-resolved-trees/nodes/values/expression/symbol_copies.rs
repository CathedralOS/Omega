//! Transplant expressions and their referenced declarations while remapping exact symbol identities.
use crate::source_resolved::SymbolResolvedTrees;
use crate::source_resolved::data::{MachineParameterContract, TypeParameter, TypeParameterKind};
use crate::source_resolved::domain::ProofFact;
use crate::source_resolved::expression::{
    ExpressionHandle, ExpressionNode, MatchPattern, StaticMachineArgument,
};
use crate::source_resolved::types::{
    FixedArrayLength, GenericApplicationOrigin, OperandLifetimeOwner, TypeConstraint, TypeReference,
};
use arena::{Handle, HandleSpan};
use std::hash::BuildHasher;
use symbols::SymbolHandle;

impl SymbolResolvedTrees {
    pub fn copy_expression_with_symbols(
        &mut self,
        source: ExpressionHandle,
        substitutions: &[(SymbolHandle, SymbolHandle)],
    ) -> ExpressionHandle {
        SymbolCopy::new(self, substitutions, &[]).expression(source)
    }

    pub fn copy_proof_fact_with_symbols(
        &mut self,
        source: Handle<ProofFact>,
        substitutions: &[(SymbolHandle, SymbolHandle)],
    ) -> Handle<ProofFact> {
        SymbolCopy::new(self, substitutions, &[]).proof_fact(source)
    }

    /// Copy a selected declaration's type operands into an application.
    /// Exact binder identities select replacements; retained source names
    /// continue to identify the declarations which supplied the type.
    pub fn copy_type_arguments(
        &mut self,
        source: HandleSpan<TypeReference>,
        type_arguments: &[(SymbolHandle, TypeReference)],
    ) -> HandleSpan<TypeReference> {
        let substitutions = type_arguments
            .iter()
            .filter_map(|(formal, actual)| {
                if let TypeReference::Named { symbol, .. } = actual {
                    Some((*formal, *symbol))
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        SymbolCopy::new(self, &substitutions, type_arguments).type_span(source)
    }

    /// Copy one resolved type reference while substituting formal type parameters
    /// with arbitrary resolved type references (including compound types).
    pub fn copy_type_reference_with_arguments(
        &mut self,
        source: &TypeReference,
        type_arguments: &[(SymbolHandle, TypeReference)],
    ) -> TypeReference {
        if type_arguments.is_empty() {
            return source.clone();
        }
        let substitutions = type_arguments
            .iter()
            .filter_map(|(formal, actual)| {
                if let TypeReference::Named { symbol, .. } = actual {
                    Some((*formal, *symbol))
                } else {
                    None
                }
            })
            .collect::<Vec<_>>();
        SymbolCopy::new(self, &substitutions, type_arguments).type_payload(source.clone())
    }

    /// Transport the complete callable type to another declaration's
    /// parameter. Local binders receive derived children of that exact
    /// parameter; supplied outer operands retain their own context.
    /// Copying only parameter/result types would lose the contract and
    /// sharing the original locals would capture another use's binders.
    pub fn copy_callable_signature(
        &mut self,
        source: &crate::source_resolved::signature::StateSignature,
        destination: SymbolHandle,
        type_arguments: &[(SymbolHandle, TypeReference)],
        selections: &[(SymbolHandle, SymbolHandle)],
    ) -> crate::source_resolved::signature::StateSignature {
        let mut substitutions = vec![(source.symbol, destination)];
        let mut cursor = 0;
        while cursor < substitutions.len() {
            let (original, copied) = substitutions[cursor];
            cursor += 1;
            let children = self
                .symbols
                .child_handles(original)
                .into_iter()
                .flatten()
                .map(|child| {
                    (
                        child,
                        self.symbols.get(child).kind,
                        self.symbols.name(child).to_owned(),
                    )
                })
                .collect::<Vec<_>>();
            let copies = self.symbols.append_generated_children_from(
                copied,
                children
                    .iter()
                    .map(|(origin, kind, name)| (*origin, *kind, name.as_str())),
            );
            substitutions.extend(
                children
                    .iter()
                    .zip(copies.handles())
                    .map(|((original, _, _), copied)| (*original, copied)),
            );
        }
        substitutions.extend(
            selections
                .iter()
                .copied()
                .filter(|(original, _)| *original != source.symbol),
        );
        substitutions.extend(type_arguments.iter().filter_map(|(formal, actual)| {
            if let TypeReference::Named { symbol, .. } = actual {
                Some((*formal, *symbol))
            } else {
                None
            }
        }));
        SymbolCopy::new(self, &substitutions, type_arguments).signature(source)
    }

    /// Copy `source`'s parameter types, return type, and contract clauses into
    /// an already-existing signature's symbol namespace so structural callable
    /// constraints from several uses can be checked for shape compatibility and
    /// combined without creating duplicate parameter symbols.
    pub fn copy_callable_contracts_into(
        &mut self,
        source: &crate::source_resolved::signature::StateSignature,
        target_signature_symbol: SymbolHandle,
        target_parameter_symbols: &[SymbolHandle],
        type_arguments: &[(SymbolHandle, TypeReference)],
        selections: &[(SymbolHandle, SymbolHandle)],
    ) -> (
        Vec<TypeReference>,
        Option<TypeReference>,
        Vec<crate::source_resolved::signature::SignatureContract>,
    ) {
        let source_parameters = self.state_parameters(source.parameters).to_vec();
        let mut substitutions = vec![(source.symbol, target_signature_symbol)];
        for (source_param, &target_param) in source_parameters
            .iter()
            .zip(target_parameter_symbols.iter())
        {
            substitutions.push((source_param.symbol, target_param));
        }
        substitutions.extend(
            selections
                .iter()
                .copied()
                .filter(|(original, _)| *original != source.symbol),
        );
        substitutions.extend(type_arguments.iter().filter_map(|(formal, actual)| {
            if let TypeReference::Named { symbol, .. } = actual {
                Some((*formal, *symbol))
            } else {
                None
            }
        }));
        let contracts = self.signature_contracts(source.contracts).to_vec();
        let mut copy = SymbolCopy::new(self, &substitutions, type_arguments);
        let parameter_types = source_parameters
            .into_iter()
            .map(|parameter| copy.type_payload(parameter.type_reference))
            .collect();
        let return_type = source
            .return_type
            .clone()
            .map(|reference| copy.type_payload(reference));
        let copied_contracts = contracts
            .into_iter()
            .map(|mut contract| {
                if let crate::source_resolved::signature::SignatureContractKind::EnsuresForResultCase {
                    result_data,
                    result_case,
                } = &mut contract.kind
                {
                    *result_data = copy.symbol(*result_data);
                    *result_case = copy.symbol(*result_case);
                }
                contract.facts = copy.proof_span(contract.facts);
                contract
            })
            .collect();
        (parameter_types, return_type, copied_contracts)
    }
}

#[inline]
fn handle_order_key<T>(handle: Handle<T>) -> (u32, u32) {
    (handle.arena_index(), handle.generation())
}

const INLINE_HANDLE_MAP_LIMIT: usize = 16;

fn handle_hash<T>(handle: Handle<T>) -> usize {
    let mut mixed = (handle.arena_index() as u64) ^ ((handle.generation() as u64) << 17);
    mixed ^= mixed >> 16;
    let low = mixed & 4_294_967_295u64;
    mixed ^= low << 11;
    mixed ^= mixed >> 19;
    mixed as usize
}

enum SmallHandleMap<T> {
    Inline {
        entries: [(Handle<T>, Handle<T>); INLINE_HANDLE_MAP_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<Option<(Handle<T>, Handle<T>)>>,
        occupied_count: usize,
    },
}

impl<T> SmallHandleMap<T> {
    fn new() -> Self {
        Self::Inline {
            entries: [(Handle::invalid(), Handle::invalid()); INLINE_HANDLE_MAP_LIMIT],
            count: 0,
        }
    }

    fn get(&self, key: Handle<T>) -> Option<Handle<T>> {
        match self {
            Self::Inline { entries, count } => entries[..*count]
                .iter()
                .find_map(|&(original, copied)| (original == key).then_some(copied)),
            Self::Spilled { slots, .. } => {
                let mask = slots.len() - 1;
                let mut slot_index = handle_hash(key) & mask;
                loop {
                    match slots[slot_index] {
                        None => return None,
                        Some((original, copied)) if original == key => return Some(copied),
                        Some(_) => slot_index = (slot_index + 1) & mask,
                    }
                }
            }
        }
    }

    fn insert_if_absent(&mut self, key: Handle<T>, value: Handle<T>) {
        match self {
            Self::Inline { entries, count } => {
                for &(original, _) in &entries[..*count] {
                    if original == key {
                        return;
                    }
                }
                if *count < INLINE_HANDLE_MAP_LIMIT {
                    entries[*count] = (key, value);
                    *count += 1;
                    return;
                }
                let mut slots = vec![None; 64];
                for &(original, copied) in &entries[..*count] {
                    insert_handle_slot_if_absent(&mut slots, original, copied);
                }
                let inserted = insert_handle_slot_if_absent(&mut slots, key, value);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for (original, copied) in slots.iter().copied().flatten() {
                        insert_handle_slot_if_absent(&mut grown, original, copied);
                    }
                    *slots = grown;
                }
                if insert_handle_slot_if_absent(slots, key, value) {
                    *occupied_count += 1;
                }
            }
        }
    }
}

fn insert_handle_slot_if_absent<T>(
    slots: &mut [Option<(Handle<T>, Handle<T>)>],
    key: Handle<T>,
    value: Handle<T>,
) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = handle_hash(key) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some((key, value));
                return true;
            }
            Some((original, _)) if original == key => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

enum SmallHandleSet<T> {
    Inline {
        entries: [Handle<T>; INLINE_HANDLE_MAP_LIMIT],
        count: usize,
    },
    Spilled {
        slots: Vec<Option<Handle<T>>>,
        occupied_count: usize,
    },
}

impl<T> SmallHandleSet<T> {
    fn new() -> Self {
        Self::Inline {
            entries: [Handle::invalid(); INLINE_HANDLE_MAP_LIMIT],
            count: 0,
        }
    }

    fn insert(&mut self, handle: Handle<T>) -> bool {
        match self {
            Self::Inline { entries, count } => {
                for &existing in &entries[..*count] {
                    if existing == handle {
                        return false;
                    }
                }
                if *count < INLINE_HANDLE_MAP_LIMIT {
                    entries[*count] = handle;
                    *count += 1;
                    return true;
                }
                let mut slots = vec![None; 64];
                for &existing in &entries[..*count] {
                    insert_handle_set_slot(&mut slots, existing);
                }
                let inserted = insert_handle_set_slot(&mut slots, handle);
                let occupied_count = *count + usize::from(inserted);
                *self = Self::Spilled {
                    slots,
                    occupied_count,
                };
                inserted
            }
            Self::Spilled {
                slots,
                occupied_count,
            } => {
                if (*occupied_count + 1) * 10 >= slots.len() * 7 {
                    let mut grown = vec![None; slots.len() * 2];
                    for existing in slots.iter().copied().flatten() {
                        insert_handle_set_slot(&mut grown, existing);
                    }
                    *slots = grown;
                }
                if insert_handle_set_slot(slots, handle) {
                    *occupied_count += 1;
                    true
                } else {
                    false
                }
            }
        }
    }
}

fn insert_handle_set_slot<T>(slots: &mut [Option<Handle<T>>], handle: Handle<T>) -> bool {
    let mask = slots.len() - 1;
    let mut slot_index = handle_hash(handle) & mask;
    loop {
        match slots[slot_index] {
            None => {
                slots[slot_index] = Some(handle);
                return true;
            }
            Some(existing) if existing == handle => return false,
            Some(_) => slot_index = (slot_index + 1) & mask,
        }
    }
}

fn build_substitution_slots(
    substitutions: &[(SymbolHandle, SymbolHandle)],
) -> Option<Box<[Option<(SymbolHandle, SymbolHandle)>]>> {
    if substitutions.len() <= INLINE_HANDLE_MAP_LIMIT {
        return None;
    }
    let slot_count = (substitutions.len().saturating_mul(2))
        .next_power_of_two()
        .max(64);
    let mut slots = vec![None; slot_count];
    for &(original, replacement) in substitutions {
        insert_handle_slot_if_absent(&mut slots, original, replacement);
    }
    Some(slots.into_boxed_slice())
}

fn build_type_argument_slots(
    type_arguments: &[(SymbolHandle, TypeReference)],
) -> Option<Box<[Option<(SymbolHandle, usize)>]>> {
    if type_arguments.len() <= INLINE_HANDLE_MAP_LIMIT {
        return None;
    }
    let slot_count = (type_arguments.len().saturating_mul(2))
        .next_power_of_two()
        .max(64);
    let mut slots = vec![None; slot_count];
    let mask = slot_count - 1;
    for (argument_index, &(formal, _)) in type_arguments.iter().enumerate() {
        let mut slot_index = handle_hash(formal) & mask;
        loop {
            match slots[slot_index] {
                None => {
                    slots[slot_index] = Some((formal, argument_index));
                    break;
                }
                Some((existing, _)) if existing == formal => break,
                Some(_) => slot_index = (slot_index + 1) & mask,
            }
        }
    }
    Some(slots.into_boxed_slice())
}

struct SymbolCopy<'program, 'substitutions> {
    program: &'program mut SymbolResolvedTrees,
    substitutions: &'substitutions [(SymbolHandle, SymbolHandle)],
    substitution_slots: Option<Box<[Option<(SymbolHandle, SymbolHandle)>]>>,
    type_arguments: &'substitutions [(SymbolHandle, TypeReference)],
    type_argument_slots: Option<Box<[Option<(SymbolHandle, usize)>]>>,
    types: SmallHandleMap<TypeReference>,
    callables: SmallHandleMap<crate::source_resolved::callable_values::RuntimeCallableContract>,
    lifetime_owners: SmallHandleMap<OperandLifetimeOwner>,
    generic_origins: Option<Vec<((u32, u32), Handle<TypeReference>)>>,
    visited_payloads: SmallHandleSet<ExpressionNode>,
}

impl<'program, 'substitutions> SymbolCopy<'program, 'substitutions> {
    fn new(
        program: &'program mut SymbolResolvedTrees,
        substitutions: &'substitutions [(SymbolHandle, SymbolHandle)],
        type_arguments: &'substitutions [(SymbolHandle, TypeReference)],
    ) -> Self {
        Self {
            program,
            substitutions,
            substitution_slots: build_substitution_slots(substitutions),
            type_arguments,
            type_argument_slots: build_type_argument_slots(type_arguments),
            types: SmallHandleMap::new(),
            callables: SmallHandleMap::new(),
            lifetime_owners: SmallHandleMap::new(),
            generic_origins: None,
            visited_payloads: SmallHandleSet::new(),
        }
    }
}

impl SymbolCopy<'_, '_> {
    fn signature(
        &mut self,
        source: &crate::source_resolved::signature::StateSignature,
    ) -> crate::source_resolved::signature::StateSignature {
        let mut copied = source.clone();
        copied.symbol = self.symbol(source.symbol);
        if source.type_parameters.is_empty() {
            copied.type_parameters = HandleSpan::empty();
        } else {
            let parameters = self
                .program
                .data_type_parameters(source.type_parameters)
                .to_vec();
            let parameters = parameters
                .into_iter()
                .map(|parameter| self.parameter(parameter))
                .collect::<Vec<_>>();
            copied.type_parameters = self
                .program
                .declarations_mut()
                .data_type_parameters
                .insert_many(parameters);
        }
        for bound in &mut copied.conformance_bounds {
            bound.binder = self.symbol(bound.binder);
            bound.trait_symbol = self.symbol(bound.trait_symbol);
            bound.arguments = self.type_span(bound.arguments);
        }
        copied.parameters = self.parameters(source.parameters);
        copied.return_type = source
            .return_type
            .clone()
            .map(|reference| self.type_payload(reference));
        if source.invokes.is_empty() {
            copied.invokes = HandleSpan::empty();
        } else {
            let invokes = self.program.signature_invokes(source.invokes).to_vec();
            copied.invokes = self
                .program
                .declarations_mut()
                .signature_invokes
                .insert_many(invokes);
        }
        if source.contracts.is_empty() {
            copied.contracts = HandleSpan::empty();
        } else {
            let contracts = self.program.signature_contracts(source.contracts).to_vec();
            let contracts = contracts
                .into_iter()
                .map(|mut contract| {
                    if let crate::source_resolved::signature::SignatureContractKind::EnsuresForResultCase {
                        result_data,
                        result_case,
                    } = &mut contract.kind
                    {
                        *result_data = self.symbol(*result_data);
                        *result_case = self.symbol(*result_case);
                    }
                    contract.facts = self.proof_span(contract.facts);
                    contract
                })
                .collect::<Vec<_>>();
            copied.contracts = self
                .program
                .declarations_mut()
                .signature_contracts
                .insert_many(contracts);
        }
        // Query only the source's and copy's owner-sorted ranges so signatures
        // without authored service reach rows pay O(log N) and zero allocations.
        if !self.program.authored_service_reach_rows.is_empty() && copied.symbol != source.symbol {
            let source_positions = self
                .program
                .authored_service_reach_rows
                .positions_owned_by(source.symbol);
            if !source_positions.is_empty() {
                let rows = source_positions
                    .map(|row_position| {
                        let mut row =
                            self.program.authored_service_reach_rows[row_position].clone();
                        row.owner = copied.symbol;
                        row
                    })
                    .collect::<Vec<_>>();
                let mut copied_rows = self
                    .program
                    .authored_service_reach_rows
                    .owned_by(copied.symbol)
                    .cloned()
                    .collect::<Vec<_>>();
                if copied_rows.len() + rows.len() <= INLINE_HANDLE_MAP_LIMIT {
                    for row in rows {
                        // Runtime rows can share their formal namespace while their
                        // supplying scope changes. Preserve each distinct authored
                        // row without duplicating an unchanged declaration record.
                        if !copied_rows.contains(&row) {
                            copied_rows.push(row.clone());
                            self.program.authored_service_reach_rows.push(row);
                        }
                    }
                } else {
                    let slot_count = (copied_rows.len() + rows.len())
                        .saturating_mul(2)
                        .next_power_of_two()
                        .max(64);
                    let mut slots: Vec<Option<usize>> = vec![None; slot_count];
                    let mask = slot_count - 1;
                    for (existing_index, existing) in copied_rows.iter().enumerate() {
                        let mut slot_index =
                            (arena::BuildIndexHasher.hash_one(existing) as usize) & mask;
                        while slots[slot_index].is_some() {
                            slot_index = (slot_index + 1) & mask;
                        }
                        slots[slot_index] = Some(existing_index);
                    }
                    for row in rows {
                        let mut slot_index =
                            (arena::BuildIndexHasher.hash_one(&row) as usize) & mask;
                        let mut duplicate = false;
                        while let Some(existing_index) = slots[slot_index] {
                            if copied_rows[existing_index] == row {
                                duplicate = true;
                                break;
                            }
                            slot_index = (slot_index + 1) & mask;
                        }
                        if !duplicate {
                            slots[slot_index] = Some(copied_rows.len());
                            copied_rows.push(row.clone());
                            self.program.authored_service_reach_rows.push(row);
                        }
                    }
                }
            }
        }
        copied
    }

    fn parameters(
        &mut self,
        source: HandleSpan<crate::source_resolved::signature::StateParameter>,
    ) -> HandleSpan<crate::source_resolved::signature::StateParameter> {
        if source.is_empty() {
            return HandleSpan::empty();
        }
        let parameters = self.program.state_parameters(source).to_vec();
        let parameters = parameters
            .into_iter()
            .map(|mut parameter| {
                parameter.symbol = self.symbol(parameter.symbol);
                parameter.type_reference = self.type_payload(parameter.type_reference);
                parameter
            })
            .collect::<Vec<_>>();
        self.program
            .declarations_mut()
            .state_parameters
            .insert_many(parameters)
    }

    fn parameter(&mut self, mut parameter: TypeParameter) -> TypeParameter {
        parameter.symbol = self.symbol(parameter.symbol);
        parameter.kind = match parameter.kind {
            TypeParameterKind::Const { type_reference } => TypeParameterKind::Const {
                type_reference: self.type_payload(type_reference),
            },
            TypeParameterKind::Value { type_reference } => TypeParameterKind::Value {
                type_reference: self.type_payload(type_reference),
            },
            TypeParameterKind::Proof { contract } => TypeParameterKind::Proof {
                contract: Box::new(self.signature(&contract)),
            },
            TypeParameterKind::Machine { contract } => TypeParameterKind::Machine {
                contract: match contract {
                    MachineParameterContract::Structural(signature) => {
                        MachineParameterContract::Structural(Box::new(self.signature(&signature)))
                    }
                    MachineParameterContract::AuthoredNominal {
                        requirement,
                        trait_arguments,
                    } => MachineParameterContract::AuthoredNominal {
                        requirement,
                        trait_arguments: self.type_span(trait_arguments),
                    },
                    MachineParameterContract::Nominal {
                        trait_definition,
                        requirement,
                        authored_path,
                        trait_arguments,
                    } => MachineParameterContract::Nominal {
                        trait_definition: self.symbol(trait_definition),
                        requirement: self.symbol(requirement),
                        authored_path,
                        trait_arguments: self.type_span(trait_arguments),
                    },
                    other => other,
                },
            },
            TypeParameterKind::Proposition { mut contract } => {
                contract.parameters = self.parameters(contract.parameters);
                TypeParameterKind::Proposition { contract }
            }
            other => other,
        };
        parameter
    }

    fn proof_fact(&mut self, source: Handle<ProofFact>) -> Handle<ProofFact> {
        if !source.is_valid() {
            return source;
        }
        let (fact, source_span) = self.proof_fact_payload(source);
        let copied = self.program.declarations_mut().proof_facts.insert(fact);
        if let Some(source_span) = source_span {
            self.program.set_proof_fact_source_span(copied, source_span);
        }
        copied
    }

    fn proof_fact_payload(
        &mut self,
        source: Handle<ProofFact>,
    ) -> (ProofFact, Option<source_text::SourceSpan>) {
        let source_span = self.program.proof_fact_source_span(source);
        let fact = self.program.declarations().proof_facts.get(source).clone();
        (self.fact_payload(fact), source_span)
    }

    fn fact_payload(&mut self, fact: ProofFact) -> ProofFact {
        match fact {
            ProofFact::Expression(expression) => ProofFact::Expression(self.expression(expression)),
            ProofFact::Membership(mut membership) => {
                membership.value = self.expression(membership.value);
                let names = self.program.domain_path_members(membership.domain).to_vec();
                membership.domain = self
                    .program
                    .declarations_mut()
                    .domain_path_members
                    .insert_many(names);
                membership.domain_symbol = self.symbol(membership.domain_symbol);
                membership.domain_arguments = self.type_span(membership.domain_arguments);
                membership.receiving_application = self.receiving_application(
                    membership.receiving_application,
                    membership.domain_arguments,
                    Some(membership.domain_symbol),
                );
                ProofFact::Membership(membership)
            }
        }
    }

    fn symbol(&self, source: SymbolHandle) -> SymbolHandle {
        if !source.is_valid() || self.substitutions.is_empty() {
            return source;
        }
        if let Some(slots) = self.substitution_slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_index = handle_hash(source) & mask;
            loop {
                match slots[slot_index] {
                    None => return source,
                    Some((original, replacement)) if original == source => return replacement,
                    Some(_) => slot_index = (slot_index + 1) & mask,
                }
            }
        }
        self.substitutions
            .iter()
            .find(|(original, _)| *original == source)
            .map_or(source, |(_, replacement)| *replacement)
    }

    fn expression(&mut self, source: ExpressionHandle) -> ExpressionHandle {
        if !source.is_valid() {
            return source;
        }
        let copied = self.program.expression_table_mut().copy_from_self(source);
        self.expression_payloads(copied);
        copied
    }

    fn expression_payloads(&mut self, copied: ExpressionHandle) {
        if !copied.is_valid() || !self.visited_payloads.insert(copied) {
            return;
        }
        let authored = self
            .program
            .expression_table()
            .materialization_source(copied);
        self.expression_payloads(authored);
        match self.program.expression_table().expression(copied) {
            ExpressionNode::Boolean(_)
            | ExpressionNode::Float(_)
            | ExpressionNode::UndeterminedNaN(_)
            | ExpressionNode::Integer(_)
            | ExpressionNode::String(_)
            | ExpressionNode::SavedSubject(_) => {}
            // A block's statements stay with their body; only executable
            // bodies hold blocks, and typing refuses one anywhere else.
            ExpressionNode::Block(block) => {
                let tail = block.tail;
                self.expression_payloads(tail);
            }
            ExpressionNode::ArrayLiteral(elements) => {
                let elements = *elements;
                self.expression_span_payloads(elements);
            }
            ExpressionNode::Atomic(atomic) => {
                let (value, result) = (atomic.value, atomic.result);
                self.expression_payloads(value);
                self.expression_payloads(result);
            }
            ExpressionNode::Binary(binary) => {
                let (left, right) = (binary.left, binary.right);
                self.expression_payloads(left);
                self.expression_payloads(right);
            }
            ExpressionNode::Indexed(indexed) => {
                let (collection, index) = (indexed.collection, indexed.index);
                self.expression_payloads(collection);
                self.expression_payloads(index);
            }
            ExpressionNode::Borrow(borrow) => {
                let target = borrow.target;
                self.expression_payloads(target);
            }
            ExpressionNode::Range(range) => {
                let (start, end) = (range.start, range.end);
                self.expression_payloads(start);
                self.expression_payloads(end);
            }
            ExpressionNode::Unary(unary) => {
                let operand = unary.operand;
                self.expression_payloads(operand);
            }
            ExpressionNode::TypeExpression(reference) => {
                let original = *reference;
                let next = self.type_reference(original);
                if next != original
                    && let ExpressionNode::TypeExpression(slot) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    *slot = next;
                }
            }
            ExpressionNode::ZeroValue(reference) => {
                let original = *reference;
                let next = self.type_reference(original);
                if next != original
                    && let ExpressionNode::ZeroValue(slot) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    *slot = next;
                }
            }
            ExpressionNode::Member(member) => {
                let (receiver, member_symbol) = (member.receiver, member.member_symbol);
                self.expression_payloads(receiver);
                let next_member_symbol = self.symbol(member_symbol);
                if next_member_symbol != member_symbol
                    && let ExpressionNode::Member(member) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    member.member_symbol = next_member_symbol;
                }
            }
            ExpressionNode::Membership(membership) => {
                let (value, domain_symbol, case_type_symbol, case_symbol) = (
                    membership.value,
                    membership.domain_symbol,
                    membership.case_type_symbol,
                    membership.case_symbol,
                );
                self.expression_payloads(value);
                let next_domain = self.symbol(domain_symbol);
                let next_case_type = self.symbol(case_type_symbol);
                let next_case = self.symbol(case_symbol);
                if (next_domain != domain_symbol
                    || next_case_type != case_type_symbol
                    || next_case != case_symbol)
                    && let ExpressionNode::Membership(membership) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    membership.domain_symbol = next_domain;
                    membership.case_type_symbol = next_case_type;
                    membership.case_symbol = next_case;
                }
            }
            ExpressionNode::Cast(cast) => {
                let (value, target_type, semantic_domain_arguments, semantic_domain_symbol) = (
                    cast.value,
                    cast.target_type,
                    cast.semantic_domain_arguments,
                    cast.semantic_domain_symbol,
                );
                self.expression_payloads(value);
                let next_target_type = self.type_reference(target_type);
                let next_domain_arguments = self.type_span(semantic_domain_arguments);
                let next_domain_symbol = self.symbol(semantic_domain_symbol);
                if (next_target_type != target_type
                    || next_domain_arguments != semantic_domain_arguments
                    || next_domain_symbol != semantic_domain_symbol)
                    && let ExpressionNode::Cast(cast) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    cast.target_type = next_target_type;
                    cast.semantic_domain_arguments = next_domain_arguments;
                    cast.semantic_domain_symbol = next_domain_symbol;
                }
            }
            ExpressionNode::RequirementBinding(binding) => {
                let (
                    machine,
                    trait_symbol,
                    declaring_trait_symbol,
                    requirement_symbol,
                    trait_arguments,
                ) = (
                    binding.machine,
                    binding.trait_symbol,
                    binding.declaring_trait_symbol,
                    binding.requirement_symbol,
                    binding.trait_arguments,
                );
                self.expression_payloads(machine);
                let next_trait = self.symbol(trait_symbol);
                let next_declaring = self.symbol(declaring_trait_symbol);
                let next_requirement = self.symbol(requirement_symbol);
                let next_arguments = self.type_span(trait_arguments);
                if (next_trait != trait_symbol
                    || next_declaring != declaring_trait_symbol
                    || next_requirement != requirement_symbol
                    || next_arguments != trait_arguments)
                    && let ExpressionNode::RequirementBinding(binding) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    binding.trait_symbol = next_trait;
                    binding.declaring_trait_symbol = next_declaring;
                    binding.requirement_symbol = next_requirement;
                    binding.trait_arguments = next_arguments;
                }
            }
            ExpressionNode::Name(path) => {
                let (static_application, head_symbol, symbol, reserved_result_of, member_symbols) = (
                    path.static_application,
                    path.head_symbol,
                    path.symbol,
                    path.reserved_result_of,
                    path.member_symbols,
                );
                if static_application.is_valid()
                    && let Some(mut application) = self
                        .program
                        .expression_table()
                        .static_member(static_application)
                        .cloned()
                {
                    self.static_argument(&mut application);
                    *self
                        .program
                        .expression_table_mut()
                        .static_member_mut(static_application)
                        .expect("declaration application remains in its owning table") =
                        application;
                }
                let next_head = self.symbol(head_symbol);
                let next_symbol = self.symbol(symbol);
                let next_reserved = self.symbol(reserved_result_of);
                if (next_head != head_symbol
                    || next_symbol != symbol
                    || next_reserved != reserved_result_of)
                    && let ExpressionNode::Name(path) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    path.head_symbol = next_head;
                    path.symbol = next_symbol;
                    path.reserved_result_of = next_reserved;
                }
                if !self.substitutions.is_empty() {
                    for position in 0..member_symbols.count() {
                        let source = self
                            .program
                            .expression_table()
                            .name_path_member_symbols(member_symbols)
                            [position as usize];
                        let replacement = self.symbol(source);
                        if replacement != source {
                            self.program
                                .expression_table_mut()
                                .set_name_path_member_symbol_at_offset(
                                    member_symbols,
                                    position,
                                    replacement,
                                );
                        }
                    }
                }
            }
            ExpressionNode::StructLiteral(literal) => {
                let (application_type, type_symbol, case_symbol, fields) = (
                    literal.application_type,
                    literal.type_symbol,
                    literal.case_symbol,
                    literal.fields,
                );
                let next_app = self.type_reference(application_type);
                let next_type = self.symbol(type_symbol);
                let next_case = case_symbol.map(|symbol| self.symbol(symbol));
                if (next_app != application_type
                    || next_type != type_symbol
                    || next_case != case_symbol)
                    && let ExpressionNode::StructLiteral(literal) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    literal.application_type = next_app;
                    literal.type_symbol = next_type;
                    literal.case_symbol = next_case;
                }
                for position in 0..fields.count() {
                    let mut field = self.program.expression_table().struct_fields(fields)
                        [position as usize]
                        .clone();
                    self.expression_payloads(field.value);
                    let next_field_symbol = self.symbol(field.field_symbol);
                    if next_field_symbol != field.field_symbol {
                        field.field_symbol = next_field_symbol;
                        self.program
                            .expression_table_mut()
                            .set_struct_field_at_offset(fields, position, field);
                    }
                }
            }
            ExpressionNode::Match(dispatch) => {
                let dispatch = *dispatch;
                for position in 0..dispatch.subjects.count() {
                    let capture =
                        self.program.expression_table().match_captures(dispatch)[position as usize];
                    let subject = self
                        .program
                        .expression_table()
                        .match_subject(capture)
                        .subject;
                    self.expression_payloads(subject);
                }
                for ordinal in 0..dispatch.arms.count() {
                    let (arm_patterns, arm_guard, arm_value) = {
                        let arm = &self.program.expression_table().match_arms(dispatch.arms)
                            [ordinal as usize];
                        (arm.patterns, arm.guard, arm.value)
                    };
                    let mut rewritten_patterns: Option<Vec<MatchPattern>> = None;
                    for pattern_pos in 0..arm_patterns.count() {
                        let component =
                            self.program.expression_table().match_patterns(arm_patterns)
                                [pattern_pos as usize];
                        match component {
                            MatchPattern::Value(pattern) => self.expression_payloads(pattern),
                            MatchPattern::Wildcard => {}
                            MatchPattern::Destructure(mut pattern) => {
                                let next_app = self.type_reference(pattern.application_type);
                                if next_app != pattern.application_type {
                                    let patterns = rewritten_patterns.get_or_insert_with(|| {
                                        self.program
                                            .expression_table()
                                            .match_patterns(arm_patterns)
                                            .to_vec()
                                    });
                                    pattern.application_type = next_app;
                                    patterns[pattern_pos as usize] =
                                        MatchPattern::Destructure(pattern);
                                }
                                self.expression_payloads(pattern.head);
                                self.expression_payloads(pattern.guard);
                                for field_ordinal in 0..pattern.fields.count() {
                                    let (field_symbol, equal_value) = {
                                        let field = &self
                                            .program
                                            .expression_table()
                                            .match_fields(pattern.fields)
                                            [field_ordinal as usize];
                                        (
                                            field.field_symbol,
                                            match field.action {
                                                super::MatchFieldAction::Equal(value) => {
                                                    Some(value)
                                                }
                                                _ => None,
                                            },
                                        )
                                    };
                                    let next_field_symbol = self.symbol(field_symbol);
                                    if let Some(value) = equal_value {
                                        self.expression_payloads(value);
                                    }
                                    if next_field_symbol != field_symbol {
                                        self.program
                                            .expression_table_mut()
                                            .match_field_mut(
                                                pattern.fields.handle_at(field_ordinal),
                                            )
                                            .field_symbol = next_field_symbol;
                                    }
                                }
                            }
                        }
                    }
                    if let Some(patterns) = rewritten_patterns {
                        let next_patterns = self
                            .program
                            .expression_table_mut()
                            .insert_match_patterns(patterns);
                        self.program
                            .expression_table_mut()
                            .match_arm_mut(dispatch.arms.handle_at(ordinal))
                            .patterns = next_patterns;
                    }
                    self.expression_payloads(arm_guard);
                    self.expression_payloads(arm_value);
                }
            }
            ExpressionNode::Call(call) if call.machine_arguments.is_empty() => {
                let (
                    callee,
                    receiver,
                    arguments,
                    target_symbol,
                    callback_result_relation,
                    requirement_application,
                    authored_selected,
                ) = (
                    call.callee,
                    call.receiver,
                    call.arguments,
                    call.target_symbol,
                    call.callback_result_relation,
                    call.requirement_application,
                    call.authored_call_binding.map(|binding| binding.selected),
                );
                self.expression_payloads(callee);
                self.expression_payloads(receiver);
                self.expression_span_payloads(arguments);
                let next_target = self.symbol(target_symbol);
                let next_relation = self.symbol(callback_result_relation);
                let next_req = self.type_reference(requirement_application);
                let next_selected = authored_selected.map(|selected| self.symbol(selected));
                if (next_target != target_symbol
                    || next_relation != callback_result_relation
                    || next_req != requirement_application
                    || next_selected != authored_selected)
                    && let ExpressionNode::Call(call) =
                        self.program.expression_table_mut().expression_mut(copied)
                {
                    call.target_symbol = next_target;
                    call.callback_result_relation = next_relation;
                    call.requirement_application = next_req;
                    if let (Some(binding), Some(selected)) =
                        (&mut call.authored_call_binding, next_selected)
                    {
                        binding.selected = selected;
                    }
                }
            }
            ExpressionNode::Call(call) => {
                let mut call = call.clone();
                self.expression_payloads(call.callee);
                self.expression_payloads(call.receiver);
                self.expression_span_payloads(call.arguments);
                call.target_symbol = self.symbol(call.target_symbol);
                call.callback_result_relation = self.symbol(call.callback_result_relation);
                call.requirement_application = self.type_reference(call.requirement_application);
                if let Some(binding) = &mut call.authored_call_binding {
                    binding.selected = self.symbol(binding.selected);
                }
                for argument in call.machine_arguments.iter_mut() {
                    self.static_argument(argument);
                }
                *self.program.expression_table_mut().expression_mut(copied) =
                    ExpressionNode::Call(call);
            }
        }
    }

    fn expression_span_payloads(&mut self, expressions: HandleSpan<ExpressionHandle>) {
        for position in 0..expressions.count() {
            let child = self
                .program
                .expression_table()
                .expression_handles(expressions)[position as usize];
            self.expression_payloads(child);
        }
    }

    fn static_argument(&mut self, argument: &mut StaticMachineArgument) {
        argument.type_reference = self.type_reference(argument.type_reference);
        argument.remap_selection_symbols(|symbol| self.symbol(symbol));
        if let Some(application) = &mut argument.application {
            for child in application.arguments.iter_mut() {
                self.static_argument(child);
            }
            if application.member.is_valid() {
                let mut member = self
                    .program
                    .expression_table()
                    .static_member(application.member)
                    .expect("copied static member belongs to the receiving expression table")
                    .clone();
                self.static_argument(&mut member);
                *self
                    .program
                    .expression_table_mut()
                    .static_member_mut(application.member)
                    .expect("copied static member remains present") = member;
            }
        }
    }

    fn type_reference(&mut self, source: Handle<TypeReference>) -> Handle<TypeReference> {
        if !source.is_valid() {
            return source;
        }
        if let Some(copied) = self.types.get(source) {
            return copied;
        }
        let reference = self
            .program
            .declarations()
            .child_type_references
            .get(source)
            .clone();
        let copied = self
            .program
            .declarations_mut()
            .child_type_references
            .insert(TypeReference::Unit);
        self.types.insert_if_absent(source, copied);
        let reference = self.type_payload(reference);
        *self
            .program
            .declarations_mut()
            .child_type_references
            .get_mut(copied) = reference;
        self.type_origins(source, copied);
        copied
    }

    fn type_origins(&mut self, source: Handle<TypeReference>, copied: Handle<TypeReference>) {
        if self.generic_origins.is_none() {
            if self
                .program
                .tables
                .types
                .generic_application_origins
                .is_empty()
            {
                return;
            }
            let mut origins =
                Vec::with_capacity(self.program.tables.types.generic_application_origins.len());
            for (_, origin) in self.program.tables.types.generic_application_origins.iter() {
                origins.push((handle_order_key(origin.instance), origin.application));
            }
            origins.sort_by_key(|&(key, _)| key);
            self.generic_origins = Some(origins);
        }
        let target = handle_order_key(source);
        let (start, end) = {
            let origins = self.generic_origins.as_deref().unwrap();
            let start = origins.partition_point(|&(key, _)| key < target);
            let mut end = start;
            while end < origins.len() && origins[end].0 == target {
                end += 1;
            }
            (start, end)
        };
        if start == end {
            return;
        }
        if end - start == 1 {
            let application = self.generic_origins.as_deref().unwrap()[start].1;
            let application = self.type_reference(application);
            self.program
                .tables
                .types
                .generic_application_origins
                .insert(GenericApplicationOrigin {
                    instance: copied,
                    application,
                });
            return;
        }
        let applications = self.generic_origins.as_deref().unwrap()[start..end]
            .iter()
            .map(|&(_, application)| application)
            .collect::<Vec<_>>();
        for application in applications {
            let application = self.type_reference(application);
            self.program
                .tables
                .types
                .generic_application_origins
                .insert(GenericApplicationOrigin {
                    instance: copied,
                    application,
                });
        }
    }

    fn type_span(&mut self, source: HandleSpan<TypeReference>) -> HandleSpan<TypeReference> {
        if source.is_empty() {
            return HandleSpan::empty();
        }
        let references = self
            .program
            .declarations()
            .child_type_references
            .span_or_empty(source)
            .to_vec();
        let copied = self
            .program
            .declarations_mut()
            .child_type_references
            .insert_many(references.iter().map(|_| TypeReference::Unit));
        for position in 0..source.count() {
            let original = source.handle_at(position);
            self.types
                .insert_if_absent(original, copied.handle_at(position));
        }
        for (position, reference) in (0..source.count()).zip(references) {
            let destination = copied.handle_at(position);
            let reference = self.type_payload(reference);
            *self
                .program
                .declarations_mut()
                .child_type_references
                .get_mut(destination) = reference;
            self.type_origins(source.handle_at(position), destination);
        }
        copied
    }

    fn type_argument(&self, formal: SymbolHandle) -> Option<&TypeReference> {
        if self.type_arguments.is_empty() {
            return None;
        }
        if let Some(slots) = self.type_argument_slots.as_deref() {
            let mask = slots.len() - 1;
            let mut slot_index = handle_hash(formal) & mask;
            loop {
                match slots[slot_index] {
                    None => return None,
                    Some((entry_formal, argument_index)) if entry_formal == formal => {
                        return Some(&self.type_arguments[argument_index].1);
                    }
                    Some(_) => slot_index = (slot_index + 1) & mask,
                }
            }
        }
        self.type_arguments
            .iter()
            .find(|(entry_formal, _)| *entry_formal == formal)
            .map(|(_, actual)| actual)
    }

    fn type_payload(&mut self, mut reference: TypeReference) -> TypeReference {
        if let TypeReference::Named { symbol, .. } = &reference
            && let Some(actual) = self.type_argument(*symbol)
        {
            return actual.clone();
        }
        let owner = reference.supplied_operand_owner();
        if owner.is_valid() {
            let declaration = self
                .program
                .tables
                .types
                .operand_lifetime_owners
                .get(owner)
                .declaration;
            let copied = self.symbol(declaration);
            if copied != declaration {
                let owner = match self.lifetime_owners.get(owner) {
                    Some(copied) => copied,
                    None => {
                        let copied = self.program.tables.types.operand_lifetime_owners.insert(
                            OperandLifetimeOwner {
                                declaration: copied,
                            },
                        );
                        self.lifetime_owners.insert_if_absent(owner, copied);
                        copied
                    }
                };
                reference.retain_supplied_operand_owner(owner);
            }
        }
        match &mut reference {
            TypeReference::Reference(borrow) => {
                borrow.referee = self.type_reference(borrow.referee)
            }
            TypeReference::Constrained(constrained) => {
                constrained.base_type = self.type_reference(constrained.base_type);
                if constrained.constraints.is_empty() {
                    constrained.constraints = HandleSpan::empty();
                } else {
                    let constraints = self
                        .program
                        .tables
                        .types
                        .constraints
                        .span_or_empty(constrained.constraints)
                        .to_vec();
                    let copied = constraints
                        .into_iter()
                        .map(|constraint| self.constraint(constraint))
                        .collect::<Vec<_>>();
                    constrained.constraints =
                        self.program.tables.types.constraints.insert_many(copied);
                }
            }
            TypeReference::FixedArray(array) => {
                array.element_type = self.type_reference(array.element_type);
                match &mut array.length {
                    FixedArrayLength::ConstParameter { symbol, .. } => {
                        *symbol = self.symbol(*symbol)
                    }
                    FixedArrayLength::ConstCall { machine, .. } => *machine = self.symbol(*machine),
                    FixedArrayLength::Expression(value) => *value = self.type_reference(*value),
                    FixedArrayLength::Literal(_) => {}
                }
            }
            TypeReference::Slice(slice) => {
                slice.element_type = self.type_reference(slice.element_type)
            }
            TypeReference::Generic(application) => {
                application.base_symbol = self.symbol(application.base_symbol);
                application.arguments = self.type_span(application.arguments);
                application.receiving_application = self.receiving_application(
                    application.receiving_application,
                    application.arguments,
                    Some(application.base_symbol),
                );
            }
            TypeReference::ConstExpression(expression) => {
                expression.expression = self.expression(expression.expression);
                expression.lexical_owner = self.symbol(expression.lexical_owner);
            }
            TypeReference::Callable { contract, .. } => {
                *contract = self.callable_contract(*contract);
            }
            TypeReference::Named { symbol, .. } => *symbol = self.symbol(*symbol),
            TypeReference::AliasUse {
                expansion,
                application,
                ..
            } => {
                **expansion = self.type_payload((**expansion).clone());
                **application = self.type_payload((**application).clone());
            }
            TypeReference::Unit => {}
        }
        reference
    }

    fn callable_contract(
        &mut self,
        source: crate::source_resolved::callable_values::RuntimeCallableContractHandle,
    ) -> crate::source_resolved::callable_values::RuntimeCallableContractHandle {
        if let Some(copied) = self.callables.get(source) {
            return copied;
        }
        let mut declaration = self
            .program
            .tables
            .declarations
            .runtime_callable_contracts
            .get(source)
            .clone();
        let copied = self
            .program
            .tables
            .declarations
            .runtime_callable_contracts
            .append(Default::default());
        self.callables.insert_if_absent(source, copied);
        declaration.lexical_owner = self.symbol(declaration.lexical_owner);
        declaration.signature = self.signature(&declaration.signature);
        *self
            .program
            .tables
            .declarations
            .runtime_callable_contracts
            .get_mut(copied) = declaration;
        copied
    }

    fn proof_span(&mut self, source: HandleSpan<ProofFact>) -> HandleSpan<ProofFact> {
        if source.is_empty() {
            return HandleSpan::empty();
        }
        let count = source.count() as usize;
        let mut facts = Vec::with_capacity(count);
        let mut spans = Vec::with_capacity(count);
        for handle in source.handles() {
            let (fact, source_span) = self.proof_fact_payload(handle);
            facts.push(fact);
            spans.push(source_span);
        }
        let copied = self
            .program
            .tables
            .declarations
            .proof_facts
            .insert_many(facts);
        for (handle, source_span) in copied.handles().zip(spans) {
            if let Some(source_span) = source_span {
                self.program.set_proof_fact_source_span(handle, source_span);
            }
        }
        copied
    }

    fn constraint(&mut self, mut constraint: TypeConstraint) -> TypeConstraint {
        match &mut constraint {
            TypeConstraint::Domain(domain) => {
                domain.arguments = self.type_span(domain.arguments);
                domain.receiving_application = self.receiving_application(
                    domain.receiving_application,
                    domain.arguments,
                    None,
                );
            }
            TypeConstraint::Named(_) | TypeConstraint::ArithmeticDomain(_) => {}
        }
        constraint
    }

    /*
        A copy owns its new argument span but still names the selected
        receiving declaration. Substituting that declaration must not
        retarget the original application or inherit its binders.
    */
    fn receiving_application(
        &mut self,
        source: crate::source_resolved::types::ReceivingApplicationHandle,
        arguments: HandleSpan<TypeReference>,
        selected: Option<SymbolHandle>,
    ) -> crate::source_resolved::types::ReceivingApplicationHandle {
        if !source.is_valid()
            || !self
                .program
                .declarations()
                .child_type_references
                .receiving_applications
                .is_valid(source)
        {
            return source;
        }
        let mut retained = self
            .program
            .declarations()
            .child_type_references
            .receiving_applications
            .get(source)
            .clone();
        retained.arguments = arguments;
        if let Some(selected) = selected
            && retained.selected.is_valid()
            && retained.selected != selected
        {
            retained.conflict = Some(
                crate::source_resolved::types::ReceivingApplicationConflict {
                    attempted_declaration: selected,
                    attempted_arguments: arguments,
                },
            );
        }
        self.program
            .declarations_mut()
            .child_type_references
            .receiving_applications
            .insert(retained)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::source_resolved::expression::{
        StaticSymbolApplication, TableCallExpression, TableNamePath,
    };
    use crate::source_resolved::name::DiagnosticName;
    use crate::source_resolved::types::{GenericTypeReference, GenericTypeReferenceStorage};
    use source_text::{SourceId, SourceSpan, Span};

    fn generic(base: SymbolHandle, arguments: HandleSpan<TypeReference>) -> TypeReference {
        TypeReference::Generic(GenericTypeReference::new(GenericTypeReferenceStorage {
            supplied_operand_owner: Default::default(),
            base_symbol: base,
            base_name: DiagnosticName::generated("Carrier"),
            lifetime_arguments: Vec::new(),
            arguments,
            ..Default::default()
        }))
    }

    #[test]
    fn proof_membership_copies_domain_arguments_and_preserves_provenance() {
        let mut program = SymbolResolvedTrees::default();
        let original = SymbolHandle::from_arena_index(3);
        let replacement = SymbolHandle::from_arena_index(4);
        let domain = program.declarations_mut().domain_path_members.insert_many([
            DiagnosticName::generated("contracts"),
            DiagnosticName::generated("Resident"),
        ]);
        let arguments = program
            .declarations_mut()
            .child_type_references
            .insert_many([TypeReference::Named {
                supplied_operand_owner: Default::default(),
                symbol: original,
                name: DiagnosticName::generated("T"),
            }]);
        let fact = program
            .declarations_mut()
            .proof_facts
            .insert(ProofFact::Membership(
                crate::source_resolved::domain::ProofMembershipFact {
                    domain,
                    domain_symbol: original,
                    domain_arguments: arguments,
                    ..Default::default()
                },
            ));
        let source_span = SourceSpan::new(SourceId(7), Span::new(11, 19));
        program.set_proof_fact_source_span(fact, source_span);
        let copied = program.copy_proof_fact_with_symbols(fact, &[(original, replacement)]);
        assert_eq!(program.proof_fact_source_span(copied), Some(source_span));
        let ProofFact::Membership(membership) = program.declarations().proof_facts.get(copied)
        else {
            panic!("copy remains membership");
        };
        assert_eq!(membership.domain_symbol, replacement);
        assert_ne!(membership.domain, domain);
        assert_eq!(
            program.domain_path_members(membership.domain),
            program.domain_path_members(domain)
        );
        assert_ne!(membership.domain_arguments, arguments);
        assert_eq!(membership.authored_domain_selection, None);
        let TypeReference::Named { symbol, .. } = program
            .declarations()
            .child_type_references
            .get(membership.domain_arguments.handle_at(0))
        else {
            panic!("domain argument remains named");
        };
        assert_eq!(*symbol, replacement);
        let ProofFact::Membership(original_fact) = program.declarations().proof_facts.get(fact)
        else {
            panic!("original remains membership");
        };
        assert_eq!(original_fact.domain_symbol, original);
        assert_eq!(original_fact.domain, domain);
        assert_eq!(original_fact.domain_arguments, arguments);
    }

    #[test]
    fn copies_span_origins_and_expression_payloads_without_mutating_originals() {
        let mut program = SymbolResolvedTrees::default();
        let original = SymbolHandle::from_arena_index(3);
        let replacement = SymbolHandle::from_arena_index(4);
        let member_symbols = program
            .expression_table_mut()
            .reserve_name_path_member_symbols(1);
        program
            .expression_table_mut()
            .set_name_path_member_symbol_at_offset(member_symbols, 0, original);
        let name = program
            .expression_table_mut()
            .insert(ExpressionNode::Name(TableNamePath {
                members: HandleSpan::empty(),
                member_symbols,
                head_symbol: original,
                symbol: original,
                static_application: arena::Handle::invalid(),
                reserved_result_of: SymbolHandle::invalid(),
            }));
        let arguments = program
            .declarations_mut()
            .child_type_references
            .insert_many([TypeReference::ConstExpression(
                crate::source_resolved::types::ConstExpressionTypeReference::new(name),
            )]);
        let application = program
            .declarations_mut()
            .child_type_references
            .insert(generic(original, HandleSpan::empty()));
        program
            .tables
            .types
            .generic_application_origins
            .insert(GenericApplicationOrigin {
                instance: arguments.handle_at(0),
                application,
            });
        let carrier = program
            .declarations_mut()
            .child_type_references
            .insert(generic(original, arguments));
        let source = program
            .expression_table_mut()
            .insert(ExpressionNode::ZeroValue(carrier));
        let source_span = SourceSpan::new(SourceId(7), Span::new(11, 19));
        program
            .expression_table_mut()
            .set_source_span(source, source_span);
        let copied = program.copy_expression_with_symbols(source, &[(original, replacement)]);
        assert_eq!(
            program.tables.bodies.expressions.source_span(copied),
            source_span
        );
        let ExpressionNode::ZeroValue(copied_carrier) =
            *program.tables.bodies.expressions.expression(copied)
        else {
            panic!("copy must retain zero construction");
        };
        assert_ne!(copied_carrier, carrier);
        let TypeReference::Generic(copied_type) = program
            .declarations()
            .child_type_references
            .get(copied_carrier)
        else {
            panic!("copy must retain generic application");
        };
        assert_eq!(copied_type.base_symbol, replacement);
        let copied_argument = copied_type.arguments.handle_at(0);
        let TypeReference::ConstExpression(copied_name) = program
            .declarations()
            .child_type_references
            .get(copied_argument)
        else {
            panic!("copy must retain static expression");
        };
        let ExpressionNode::Name(copied_path) = program
            .expression_table()
            .expression(copied_name.expression)
        else {
            panic!("copy must retain name");
        };
        assert_eq!(copied_path.symbol, replacement);
        assert_eq!(
            program
                .expression_table()
                .name_path_member_symbols(copied_path.member_symbols),
            [replacement]
        );
        let origin = program
            .tables
            .types
            .generic_application_origins
            .iter()
            .find_map(|(_, origin)| (origin.instance == copied_argument).then_some(origin))
            .expect("copied span origin");
        let TypeReference::Generic(origin_application) = program
            .declarations()
            .child_type_references
            .get(origin.application)
        else {
            panic!("copy must retain origin application");
        };
        assert_eq!(origin_application.base_symbol, replacement);
        let ExpressionNode::Name(original_path) =
            program.tables.bodies.expressions.expression(name)
        else {
            panic!("original remains a name");
        };
        assert_eq!(original_path.symbol, original);
        let TypeReference::Generic(original_type) =
            program.declarations().child_type_references.get(carrier)
        else {
            panic!("original remains generic");
        };
        assert_eq!(original_type.base_symbol, original);
        assert_eq!(original_type.arguments, arguments);
    }

    #[test]
    fn rebases_nested_static_arguments_simultaneously_and_preserves_absence() {
        let mut program = SymbolResolvedTrees::default();
        let original = SymbolHandle::from_arena_index(3);
        let replacement = SymbolHandle::from_arena_index(4);
        let argument = StaticMachineArgument {
            authored_selection: None,
            authored_selection_target: None,
            type_reference: Handle::invalid(),
            path: Box::new([]),
            application: None,
            const_literal: None,
            evidence_projection: None,
            symbol: original,
            projected_requirement: Some(Box::new(
                crate::source_resolved::expression::ProjectedRequirement {
                    conformance: original,
                    requirement: original,
                },
            )),
            signature_free_requirement: Some(Box::new(Ok(
                crate::source_resolved::expression::ResolvedSignatureFreeRequirement {
                    trait_definition: original,
                    declaring_trait: original,
                    requirement: original,
                },
            ))),
        };
        let source = program
            .expression_table_mut()
            .insert(ExpressionNode::Call(Box::new(TableCallExpression {
                callee: ExpressionHandle::invalid(),
                target_is_static: false,
                authored_call_binding: None,
                receiver: ExpressionHandle::invalid(),
                target_symbol: original,
                callback_result_relation: SymbolHandle::invalid(),
                target: DiagnosticName::generated("run"),
                requirement_application: arena::Handle::invalid(),
                lifetime_arguments: Box::default(),
                machine_arguments: vec![StaticMachineArgument {
                    application: Some(Box::new(StaticSymbolApplication {
                        member: arena::Handle::invalid(),
                        lifetime_arguments: Box::new([]),
                        arguments: vec![argument.clone()].into_boxed_slice(),
                    })),
                    ..argument
                }]
                .into_boxed_slice(),
                arguments: HandleSpan::empty(),
                evidence_arguments: Box::new([]),
                operational_acknowledgement: Default::default(),
            })));
        let copied = program.copy_expression_with_symbols(
            source,
            &[
                (original, replacement),
                (replacement, SymbolHandle::from_arena_index(5)),
                (SymbolHandle::invalid(), original),
            ],
        );
        let ExpressionNode::Call(call) = program.tables.bodies.expressions.expression(copied)
        else {
            panic!("copy remains a call");
        };
        assert_eq!(call.target_symbol, replacement);
        assert!(!call.callee.is_valid());
        assert!(!call.receiver.is_valid());
        assert!(!call.machine_arguments[0].type_reference.is_valid());
        assert_eq!(call.machine_arguments[0].symbol, replacement);
        assert_eq!(
            call.machine_arguments[0].projected_requirement.as_deref(),
            Some(&crate::source_resolved::expression::ProjectedRequirement {
                conformance: replacement,
                requirement: replacement,
            })
        );
        assert_eq!(
            call.machine_arguments[0]
                .signature_free_requirement
                .as_deref()
                .copied(),
            Some(Ok(
                crate::source_resolved::expression::ResolvedSignatureFreeRequirement {
                    trait_definition: replacement,
                    declaring_trait: replacement,
                    requirement: replacement,
                }
            ))
        );
        assert_eq!(
            call.machine_arguments[0]
                .application
                .as_ref()
                .expect("nested application")
                .arguments[0]
                .symbol,
            replacement
        );
        assert!(
            !program
                .copy_expression_with_symbols(ExpressionHandle::invalid(), &[])
                .is_valid()
        );
    }

    #[test]
    fn small_handle_map_preserves_first_entry_across_inline_spill_and_growth() {
        let mut handle_map: SmallHandleMap<TypeReference> = SmallHandleMap::new();
        for arena_index in (0u32..80).rev() {
            let key = Handle::from_parts(arena_index, 1);
            let first_value = Handle::from_parts(arena_index + 1000, 1);
            let duplicate_value = Handle::from_parts(arena_index + 9000, 1);
            handle_map.insert_if_absent(key, first_value);
            handle_map.insert_if_absent(key, duplicate_value);
            assert_eq!(handle_map.get(key), Some(first_value));
        }
        // Same arena_index with a different generation is distinct.
        for arena_index in 0u32..80 {
            let key_gen1 = Handle::from_parts(arena_index, 1);
            let key_gen2 = Handle::from_parts(arena_index, 2);
            let value_gen2 = Handle::from_parts(arena_index + 2000, 2);
            assert_eq!(handle_map.get(key_gen2), None);
            handle_map.insert_if_absent(key_gen2, value_gen2);
            assert_eq!(handle_map.get(key_gen2), Some(value_gen2));
            assert_eq!(
                handle_map.get(key_gen1),
                Some(Handle::from_parts(arena_index + 1000, 1))
            );
        }
    }

    #[test]
    fn small_handle_set_tracks_distinct_handles_across_spill_and_growth() {
        let mut handle_set: SmallHandleSet<ExpressionNode> = SmallHandleSet::new();
        for arena_index in (0u32..80).rev() {
            let handle = Handle::from_parts(arena_index, 1);
            assert!(handle_set.insert(handle));
            assert!(!handle_set.insert(handle));
        }
        for arena_index in 0u32..80 {
            let handle_gen1 = Handle::from_parts(arena_index, 1);
            let handle_gen2 = Handle::from_parts(arena_index, 2);
            assert!(!handle_set.insert(handle_gen1));
            assert!(handle_set.insert(handle_gen2));
            assert!(!handle_set.insert(handle_gen2));
        }
    }

    #[test]
    fn large_substitution_and_type_argument_tables_preserve_first_entry() {
        let mut program = SymbolResolvedTrees::default();
        let mut substitutions = Vec::new();
        let mut type_arguments = Vec::new();
        for entry_index in 0u32..32 {
            let formal = Handle::from_parts(entry_index + 1, 1);
            let first_replacement = Handle::from_parts(entry_index + 100, 1);
            let duplicate_replacement = Handle::from_parts(entry_index + 500, 1);
            substitutions.push((formal, first_replacement));
            substitutions.push((formal, duplicate_replacement));
            type_arguments.push((
                formal,
                TypeReference::Named {
                    name: crate::source_resolved::name::DiagnosticName::generated_static("first"),
                    symbol: first_replacement,
                    supplied_operand_owner: Handle::invalid(),
                },
            ));
            type_arguments.push((
                formal,
                TypeReference::Named {
                    name: crate::source_resolved::name::DiagnosticName::generated_static(
                        "duplicate",
                    ),
                    symbol: duplicate_replacement,
                    supplied_operand_owner: Handle::invalid(),
                },
            ));
        }
        let copy = SymbolCopy::new(&mut program, &substitutions, &type_arguments);
        for entry_index in 0u32..32 {
            let formal = Handle::from_parts(entry_index + 1, 1);
            let expected = Handle::from_parts(entry_index + 100, 1);
            assert_eq!(copy.symbol(formal), expected);
            match copy.type_argument(formal) {
                Some(TypeReference::Named { symbol, .. }) => assert_eq!(*symbol, expected),
                other => panic!("expected first named type argument, got {other:?}"),
            }
        }
        let missing = Handle::from_parts(999, 1);
        assert_eq!(copy.symbol(missing), missing);
        assert!(copy.type_argument(missing).is_none());
    }

    #[test]
    fn signature_copy_deduplicates_authored_service_reach_rows_across_spill() {
        let mut program = SymbolResolvedTrees::default();
        let source_symbol = Handle::from_parts(10, 1);
        let copied_symbol = Handle::from_parts(20, 1);
        let unrelated_symbol = Handle::from_parts(30, 1);
        for row_index in 0u32..24 {
            let row = crate::source_resolved::signature::AuthoredServiceReachRow {
                owner: source_symbol,
                keyword_source_spans: vec![source_text::SourceSpan::new(
                    source_text::SourceId(0),
                    source_text::Span::new(row_index as usize, row_index as usize + 1),
                )],
                targets: Vec::new(),
                installation_bound: row_index % 2 == 0,
            };
            program.authored_service_reach_rows.push(row.clone());
            // Duplicate every third row in the source owner and pre-seed the first four on destination.
            if row_index % 3 == 0 {
                program.authored_service_reach_rows.push(row.clone());
            }
            if row_index < 4 {
                let mut pre_existing = row;
                pre_existing.owner = copied_symbol;
                program.authored_service_reach_rows.push(pre_existing);
            }
        }
        program.authored_service_reach_rows.push(
            crate::source_resolved::signature::AuthoredServiceReachRow {
                owner: unrelated_symbol,
                keyword_source_spans: Vec::new(),
                targets: Vec::new(),
                installation_bound: false,
            },
        );
        let signature = crate::source_resolved::signature::StateSignature {
            symbol: source_symbol,
            ..Default::default()
        };
        let substitutions = [(source_symbol, copied_symbol)];
        let copied = SymbolCopy::new(&mut program, &substitutions, &[]).signature(&signature);
        assert_eq!(copied.symbol, copied_symbol);
        assert_eq!(
            program
                .authored_service_reach_rows_for(copied_symbol)
                .count(),
            24
        );
        assert_eq!(
            program
                .authored_service_reach_rows_for(unrelated_symbol)
                .count(),
            1
        );
    }
}
